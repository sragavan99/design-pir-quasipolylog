import DesignPIR.Lib.TreeServers.PrepLeaf

/-! Address certificate for the leaf preprocessing wrapper. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeServers

open private prepSetupBank prepLeafInitGlue prepLeafInitCode prepLeafRegionBody
  prep_leaf_init_execWithin initial_prep_leaf_prefix PrepLeafRegisters.update_offset
  PrepLeafRegisters.update_index from DesignPIR.Lib.TreeServers.PrepLeaf

open private packedWordCountCore from DesignPIR.Lib.RamKit.PackedLayout in
private theorem prepLeafInitCode_regOnly {r : ℕ} (bank : Fin 32 → Fin r) :
    IsRegOnlyCode (prepLeafInitCode bank) := by
  unfold prepLeafInitCode prepLeafInitGlue packedWordCountCode packedWordCountCore
  simp [Code.rename, Op.rename, Op.bin, Op.width, IsRegOnlyCode, IsRegOnlyOp]

private theorem prep_leaf_region_body_execBounded {r W L n J header C R T : ℕ}
    (bank : Fin 32 → Fin r) (hbank : bank.Injective) (regionCode : Code Basis.standard r)
    (table : Bits (C * R)) (origin : Data r) (hC : Fits W C) (hD : Fits W (C * R))
    (hregion : ∀ (k : Fin C) (u : Data r), PrepLeafRegionCall bank W n J header C R table origin k u →
      ∃ v, ExecBounded W L regionCode u v T ∧ PrepLeafRegionResult bank W n J header C R table origin k v)
    {x : Data r} {k : ℕ} (hk : k < C) (h : PrepLeafInvariant bank W n J header C R table origin k x) :
    ∃ y, ExecBounded W L (prepLeafRegionBody bank regionCode) x y (T + 2) ∧
      PrepLeafInvariant bank W n J header C R table origin (k + 1) y ∧ y.regs (bank 27) = k + 1 := by
  let a := x.set (bank 29) (k * R)
  have hcalc : ExecBounded W L (.op (.bin .mul (bank 29) (bank 27) (bank 28)) : Code Basis.standard r) x a 1 := by
    have hfit := hD.of_le (Nat.mul_le_mul_right R hk.le)
    simpa only [a, BinOp.eval, h.regs.index, h.regs.regionLength] using
      (ExecBounded.bin (w := W) (L := L) (x := x) (d := bank 29) (i := bank 27) (j := bank 28) (f := .mul)
        (by simpa only [BinOp.eval, h.regs.index, h.regs.regionLength] using hfit))
  have ha : PrepLeafRegionCall bank W n J header C R table origin ⟨k, hk⟩ a := by
    refine ⟨⟨PrepLeafRegisters.update_offset hbank h.regs _, h.packed, h.inputFrame⟩, ?_⟩
    simp [a, Data.set]
  obtain ⟨v, hv, hpost⟩ := hregion ⟨k, hk⟩ a ha
  let y := v.set (bank 27) (k + 1)
  have hinc : ExecBounded W L (.op (.bin .add (bank 27) (bank 27) (bank 30)) : Code Basis.standard r) v y 1 := by
    have hvfit := hC.of_le hk
    simpa only [y, hpost.regs.index, hpost.regs.one, BinOp.eval] using
      (ExecBounded.bin (w := W) (L := L) (x := v) (d := bank 27) (i := bank 27) (j := bank 30) (f := .add)
        (by simpa only [BinOp.eval, hpost.regs.index, hpost.regs.one] using hvfit))
  have hy := PrepLeafRegisters.update_index hbank hpost.regs (k + 1)
  refine ⟨y, (hcalc.seq (hv.seq hinc)).mono (by omega), ⟨hy, ?_, hpost.inputFrame⟩, hy.index⟩
  have hpacked := hpost.packed
  rw [overwrite_prep_leaf_prefix] at hpacked
  exact hpacked

set_option maxHeartbeats 1000000 in
/-- The leaf wrapper preserves the frontier of its callbacks and returns the legacy packed
output at its original header. The header and each output word lie below the frontier. -/
theorem prep_leaf_code_execBounded {r W L n b jStar level C R T : ℕ}
    (bank : Fin 32 → Fin r) (hbank : bank.Injective) (regionCode : Code Basis.standard r)
    {x : Data r} (db : Bits n) (table : Bits (C * R))
    (hmem : x.mem = (Data.init (n :: b :: pack W db) : Data r).mem)
    (hW : 0 < W) (hn : 2 ≤ n) (hfit : Fits W (2 * n))
    (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i)
    (hC : C = 2 ^ componentBits (firstTreeStage n) jStar (level + 1))
    (hD : C * R = 2 ^ storageBits (firstTreeStage n) jStar level)
    (hend : Fits W (3 + packedWordCount W n + 1 + packedWordCount W (C * R)))
    (hL : 3 + packedWordCount W n + packedWordCount W (C * R) < L)
    (hregion : ∀ (k : Fin C) (u : Data r),
      PrepLeafRegionCall bank W n (firstTreeStage n) (3 + packedWordCount W n) C R table x k u →
      ∃ v, ExecBounded W L regionCode u v T ∧
        PrepLeafRegionResult bank W n (firstTreeStage n) (3 + packedWordCount W n) C R table x k v) :
    ∃ y, ExecBounded W L (prepLeafCode bank regionCode jStar level) x y (prepLeafTime n jStar level C T) ∧
      y.regs (bank 20) = 3 + packedWordCount W n ∧
      outputList y.mem (y.regs (bank 20)) = pack W table ∧
      (∀ a < 3 + packedWordCount W n, y.mem a = x.mem a) := by
  let J := firstTreeStage n
  let header := 3 + packedWordCount W n
  have hheader : (x.comap (prepSetupBank bank)).mem 1 = n := by
    change x.mem 1 = n
    rw [hmem]
    rfl
  have hfitHeader : Fits W header := hend.of_le (by dsimp [header]; omega)
  have hfitD : Fits W (C * R) := hD.symm ▸ (hfits level le_rfl).stored
  have hCpos : 0 < C := hC.symm ▸ Nat.two_pow_pos _
  have hfitC : Fits W C := by
    rw [hC]
    exact ((hfits level le_rfl).stored).of_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hsb : (prepSetupBank bank).Injective := hbank.comp (Fin.castAdd_injective 24 8)
  obtain ⟨a, ha, haPost, _⟩ := TreeMain.execBounded_rename_post hsb (L := 2) (x := x)
    (server_setup_code_execBounded .prep hheader (by decide) hn hfit hstage hfits hfitHeader)
  have ha0 : a.regs (bank 0) = J := haPost.stage
  have ha4 : a.regs (bank 4) = C := haPost.components.trans hC.symm
  have ha6 : a.regs (bank 6) = C * R := haPost.storedLength.trans hD.symm
  have ha16 : a.regs (bank 16) = n := haPost.databaseLength
  have ha18 : a.regs (bank 18) = 3 := haPost.payloadBase
  have ha20 : a.regs (bank 20) = header := haPost.payloadEnd
  have ham : a.mem = x.mem := haPost.mem
  obtain ⟨u, hu, huRegs, hum⟩ := prep_leaf_init_execWithin bank hbank hW hCpos hfitD hend
    ha0 ha4 ha6 ha16 ha18 ha20
  have hSetup := ExecBounded.mono_bound (show 2 ≤ L by omega) ha
  have hInit := ExecBounded.of_execWithin_regOnly (L := L) (prepLeafInitCode_regOnly bank) hu
  have huMem : u.mem = x.mem := hum.trans ham
  have hprefix := initial_prep_leaf_prefix hW (huMem.trans hmem) table
  let Inv := PrepLeafInvariant bank W n J header C R table x
  have huInv : Inv (u.regs (bank 27)) u := by
    rw [huRegs.index]
    exact ⟨huRegs, hprefix, fun a _ => congrFun huMem a⟩
  obtain ⟨v, hv, hvInv, _⟩ := TreeMain.execBounded_loop_count (body := prepLeafRegionBody bank regionCode)
    (index := bank 27) (limit := bank 4) (T := T + 2) Inv
    (fun _ h => h.regs.components)
    (fun _ h hi => prep_leaf_region_body_execBounded bank hbank regionCode table x hfitC hfitD hregion hi h)
    (x := u) (by rw [huRegs.index]; exact Nat.zero_le _) huInv
  let y := v.write header (packedWordCount W (C * R))
  have hStore : v.regs (bank 20) < L := hvInv.regs.outputHeader.symm ▸ (by dsimp [header]; omega)
  have hy : ExecBounded W L (.op (.store (bank 20) (bank 26)) : Code Basis.standard r) v y 1 := by
    simpa only [y, hvInv.regs.outputHeader, hvInv.regs.outputWords] using
      (ExecBounded.store (B := Basis.standard) (w := W) (s := bank 26) hStore)
  have hyHeader : y.regs (bank 20) = header := hvInv.regs.outputHeader
  refine ⟨y, (hSetup.seq (hInit.seq (hv.seq hy))).mono ?_, hyHeader, ?_, ?_⟩
  · rw [huRegs.index, Nat.sub_zero]
    unfold prepLeafTime
    have eq : T + 2 + 2 = T + 4 := by omega
    rw [eq]
    omega
  · rw [hyHeader, outputList_eq_iff]
    refine ⟨?_, ?_⟩
    · simp [y, Data.write, length_pack hW]
    · have hp := hvInv.packed
      rw [prep_leaf_prefix_all] at hp
      intro i
      change y.mem (header + 1 + i.val) = (pack W table)[i.val]
      rw [show y.mem (header + 1 + i.val) = v.mem (header + 1 + i.val) by
        have hne : header + 1 + i.val ≠ header := by omega
        simp [y, Data.write, hne]]
      exact hp i
  · intro a ha'
    have hne : a ≠ header := by omega
    exact (show y.mem a = v.mem a by simp [y, Data.write, hne]).trans (hvInv.inputFrame a ha')

end DesignPIR.Lib.RTreeTime
