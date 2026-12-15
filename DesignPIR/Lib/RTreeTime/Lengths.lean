import DesignPIR.Lib.Legacy.Proofs.lem_depir_tree
import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.RTimingFacts.Tree
import DesignPIR.Lib.TreeServers.Lengths

/-! The canonical tree lengths routine and its common storage output. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild TreeServers RTimingFacts Finset Filter

open private firstStageBank initLevelRegisters init_level_registers_exec lengthsSetupCode
  lengthsLevelBase lengthsOutputBase lengthsWordBound emitBank length_payload_eq
  tree_height_le_t count_weight_le from DesignPIR.Lib.TreeServers.Lengths
open private recordLevelCode record_level_code_exec stepBank
  from DesignPIR.Lib.TreeServers.LengthTable
open private chooseSumBody from DesignPIR.Lib.TreeServers.Binomial

private theorem execWithin_end_eq {r W B T T' : ℕ} {c : Code Basis.standard r}
    {x y z : Data r} (h : ExecWithin W c x y T) (h' : ExecBounded W B c x z T') :
    y = z := by
  obtain ⟨_, _, hy⟩ := h
  obtain ⟨_, _, hz⟩ := h'
  exact (hy.unique hz.toExec).1

private theorem lengths_setup_bounded {W B n : ℕ} (hn : 2 ≤ n)
    (hfit : Fits W (2 * n)) (haddr : 1 < B) :
    ∃ y, ExecBounded W B lengthsSetupCode (.init [n]) y (TwoClient.stageSteps n + 7) ∧
      y.regs 0 = firstTreeStage n ∧ y.regs 1 = lagrangeWidth (firstTreeStage n) ∧
      y.regs 2 = 1 ∧ y.regs 3 = 0 ∧ y.regs 16 = 0 := by
  let x : Data 20 := .init [n]
  let x₁ := x.set 17 1
  let x₂ := x₁.set 0 n
  have hfit₁ : Fits W 1 := hfit.of_le (by omega)
  have h₁ : ExecBounded (B := Basis.standard) W B (.op (.const 17 1) : Code Basis.standard 20) x x₁ 1 :=
    ExecBounded.const hfit₁
  have h₂ : ExecBounded (B := Basis.standard) W B (.op (.load 0 17) : Code Basis.standard 20) x₁ x₂ 1 :=
    ExecBounded.load haddr
  have hstage : (x₂.comap firstStageBank).regs 0 = n := by change x₂.regs 0 = n; simp [x₂, Data.set]
  obtain ⟨u, hu, _, _, hu1, hu2⟩ :=
    TwoClient.stage_code_exec (x₂.comap firstStageBank) hn hstage hfit
  have hb : firstStageBank.Injective := Fin.castAdd_injective 8 12
  let x₃ := u.extend firstStageBank x₂
  have reg (i : Fin 8) : x₃.regs (firstStageBank i) = u.regs i := hb.extend_apply ..
  obtain ⟨y, hy, hdata⟩ := init_level_registers_exec ((reg 1).trans hu1) ((reg 2).trans hu2) hfit₁
  refine ⟨y, ?_, hdata⟩
  have hs := ExecBounded.of_execWithin_regOnly (L := B) (by decide) (hu.rename hb)
  have hi := ExecBounded.of_execWithin_regOnly (L := B) (by decide) hy.within
  exact (h₁.seq (h₂.seq (hs.seq hi))).mono (by omega)

private theorem length_step_regOnly (jStar level : ℕ) : IsRegOnlyCode (lengthStepCode jStar level) := by
  simp [lengthStepCode, storedLengthCode, capsCode, chooseSumCode, chooseSumBody, Code.rename,
    Op.rename, Op.bin, IsRegOnlyCode, IsRegOnlyOp]

private theorem record_level_bounded {W B J jStar base level count : ℕ} {x : Data 20}
    (h₄ : x.regs 4 = levelValues J jStar level 0) (hcount : Fits W count)
    (hfitAddr : Fits W (base + 3 * level + 2)) (haddr : base + 3 * level + 2 < B)
    (hfitSeed : Fits W (x.regs 16 + count * levelValues J jStar level 0)) :
    ∃ y, ExecBounded W B (recordLevelCode base level count) x y 9 := by
  unfold recordLevelCode
  refine ⟨_, (ExecBounded.const (hfitAddr.of_le (by omega))).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const (hfitAddr.of_le (by omega))).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const hfitAddr).seq
    ((ExecBounded.store ?_).seq
    ((ExecBounded.const hcount).seq ((ExecBounded.bin ?_).seq (ExecBounded.bin ?_))))))))⟩
  · simpa [Data.set] using (show base + 3 * level < B by omega)
  · simpa [Data.set] using (show base + 3 * level + 1 < B by omega)
  · simpa [Data.set] using haddr
  · simpa [Data.set, Data.write, BinOp.eval, h₄] using
      hfitSeed.of_le (Nat.le_add_left (count * levelValues J jStar level 0) (x.regs 16))
  · simpa [Data.set, Data.write, BinOp.eval, h₄] using hfitSeed

set_option maxHeartbeats 1200000 in
private theorem length_table_bounded {W B J jStar base level : ℕ} (counts : List ℕ) {x : Data 20}
    (hstage : (level + counts.length) * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar level)
    (hR : x.regs 2 = outputCount J jStar level) (hC : x.regs 3 = componentBits J jStar level)
    (hfitJ : Fits W J) (hfitAddr : Fits W (base + 3 * (level + counts.length)))
    (haddr : base + 3 * (level + counts.length) ≤ B)
    (hfits : ∀ i < counts.length, LevelFits W J jStar (level + i))
    (hcounts : ∀ count ∈ counts, Fits W count)
    (hseed : Fits W (x.regs 16 + weightedSeed J jStar counts level)) :
    ∃ y, ExecBounded W B (lengthTableCode base jStar counts level) x y
        (lengthTableTime J jStar counts level) ∧
      (∀ i < counts.length, ∀ tag : Fin 3,
        y.mem (base + 3 * (level + i) + tag.val) = levelValues J jStar (level + i) tag) ∧
      (∀ p, p < base + 3 * level ∨ base + 3 * (level + counts.length) ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = x.regs 16 + weightedSeed J jStar counts level := by
  induction counts generalizing level x with
  | nil =>
    refine ⟨x.set 0 (x.regs 0), ExecBounded.copy, ?_, ?_, ?_⟩
    · simp
    · intros; rfl
    · simp [weightedSeed, Data.set]
  | cons count counts ih =>
    have hstage₁ : (level + 1) * jStar ≤ J :=
      (Nat.mul_le_mul_right _ (by simp)).trans hstage
    have hfits₀ : LevelFits W J jStar level := by simpa only [Nat.add_zero] using hfits 0 (by simp)
    obtain ⟨u, hu, hu0, hu1, hu2, hu3, hu4, hu5, hu6, hum⟩ :=
      length_step_code_exec (x := x.comap stepBank) hstage₁ hJ hN hR hC hfitJ
        hfits₀.stored hfits₀.caps hfits₀.query hfits₀.answer hfits₀.output
    have hb : stepBank.Injective := Fin.castAdd_injective 16 4
    let x₁ := u.extend stepBank x
    have h₁ : ExecBounded W B ((lengthStepCode jStar level).rename stepBank) x x₁
        (lengthStepTime J jStar level) := by
      obtain ⟨m, hm, he⟩ := ExecBounded.of_execWithin_regOnly (L := B) (length_step_regOnly ..) hu
      exact (TreeMain.execBoundedExact_rename hb he).within.mono hm
    have hx₁ (i : Fin 16) : x₁.regs (stepBank i) = u.regs i := hb.extend_apply ..
    have h₁seed : x₁.regs 16 = x.regs 16 := Function.extend_apply' _ _ _ (by decide)
    have haddr₁ : Fits W (base + 3 * level + 2) := hfitAddr.of_le (by simp; omega)
    have hbelow₁ : base + 3 * level + 2 < B := by simp only [List.length_cons] at haddr; omega
    have hseed₁ : Fits W (x₁.regs 16 + count * levelValues J jStar level 0) := by
      rw [h₁seed]
      refine hseed.of_le ?_
      simp only [weightedSeed, levelValues, Matrix.cons_val_zero]
      omega
    obtain ⟨x₂, hx₂, htable₂, hmem₂, hseed₂, hframe₂⟩ := record_level_code_exec
      ((hx₁ 4).trans hu4) ((hx₁ 5).trans hu5) ((hx₁ 6).trans hu6)
      (hcounts count (by simp)) haddr₁ hseed₁
    obtain ⟨x₂', hx₂'⟩ := record_level_bounded ((hx₁ 4).trans hu4)
      (hcounts count (by simp)) haddr₁ hbelow₁ hseed₁
    have heq := execWithin_end_eq hx₂ hx₂'
    subst x₂'
    have htail : level + 1 + counts.length = level + (count :: counts).length := by simp; omega
    have h₃fit (i : ℕ) (hi : i < counts.length) : LevelFits W J jStar (level + 1 + i) := by
      rw [show level + 1 + i = level + (i + 1) by omega]
      apply hfits
      simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
    have h₂seed : x₂.regs 16 + weightedSeed J jStar counts (level + 1) =
        x.regs 16 + weightedSeed J jStar (count :: counts) level := by
      rw [hseed₂, h₁seed, weightedSeed, ← Nat.add_assoc]
      rfl
    obtain ⟨y, hy, htable, hmem, hseed'⟩ := ih (level := level + 1) (x := x₂)
      (by simpa only [htail] using hstage) ((hframe₂ 0).trans ((hx₁ 0).trans hu0))
      ((hframe₂ 1).trans ((hx₁ 1).trans hu1)) ((hframe₂ 2).trans ((hx₁ 2).trans hu2))
      ((hframe₂ 3).trans ((hx₁ 3).trans hu3)) (by simpa only [htail] using hfitAddr)
      (by simpa only [htail] using haddr) h₃fit
      (fun a ha => hcounts a (List.mem_cons_of_mem _ ha)) (by rwa [h₂seed])
    refine ⟨y, (h₁.seq (hx₂'.seq hy)).mono (by simp only [lengthTableTime]; omega),
      ?_, ?_, hseed'.trans h₂seed⟩
    · intro i hi tag
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [hmem _ (Or.inl (by have := tag.isLt; omega)), htable₂]
      | succ i =>
        rw [show level + (i + 1) = level + 1 + i by omega]
        exact htable i (Nat.lt_of_succ_lt_succ hi) tag
    · intro p hp
      exact (hmem p (hp.imp (by omega) (fun h => by simpa only [htail] using h))).trans
        ((hmem₂ p (hp.imp id (by simp; omega))).trans (congrFun hum p))

open private treeLengthSources treeLengthSources_length copyFixedWordCode appendFixedCopies
  emitTreeLengthHeaderCode emitTreeLengthsCore treeLengthSource_lt
  from DesignPIR.Lib.TreeServers.LengthEmit

private theorem copy_fixed_word_bounded {W B src dst : ℕ} (x : Data 4)
    (hsrc : Fits W src) (hdst : Fits W dst) (hsrcB : src < B) (hdstB : dst < B) :
    ∃ y, ExecBounded W B (copyFixedWordCode src dst) x y 4 := by
  unfold copyFixedWordCode
  refine ⟨_, (ExecBounded.const hsrc).seq
    ((ExecBounded.load ?_).seq ((ExecBounded.const hdst).seq (ExecBounded.store ?_)))⟩
  · simpa [Data.set] using hsrcB
  · simpa [Data.set] using hdstB

private theorem append_fixed_copies_bounded {W B : ℕ} (sources : List ℕ) {dst steps : ℕ}
    {preceding : Code Basis.standard 4} {x y : Data 4}
    (hprefix : ExecBounded W B preceding x y steps)
    (hsrc : ∀ a ∈ sources, Fits W a ∧ a < B)
    (hdst : Fits W (dst + sources.length)) (hdstB : dst + sources.length ≤ B) :
    ∃ z, ExecBounded W B (appendFixedCopies sources dst preceding) x z
      (steps + 4 * sources.length) := by
  induction sources generalizing dst steps preceding y with
  | nil => simpa [appendFixedCopies] using Exists.intro y hprefix
  | cons src sources ih =>
    obtain ⟨v, hv⟩ := copy_fixed_word_bounded (dst := dst) y (hsrc src (by simp)).1
      (hdst.of_le (by omega)) (hsrc src (by simp)).2 (by simp only [List.length_cons] at hdstB; omega)
    have heq : dst + 1 + sources.length = dst + (src :: sources).length := by simp; omega
    obtain ⟨z, hz⟩ := ih (hprefix.seq hv)
      (fun a ha => hsrc a (List.mem_cons_of_mem _ ha)) (heq.symm ▸ hdst) (heq.symm ▸ hdstB)
    exact ⟨z, by
      simpa only [appendFixedCopies, List.length_cons, Nat.mul_succ, Nat.add_assoc,
        Nat.add_comm 4] using hz⟩

private theorem emit_tree_length_header_bounded {W B outBase length : ℕ} (x : Data 4)
    (hout : Fits W (outBase + 1)) (hlen : Fits W length) (hB : outBase + 1 < B) :
    ∃ y, ExecBounded W B (emitTreeLengthHeaderCode outBase length) x y 5 := by
  unfold emitTreeLengthHeaderCode
  refine ⟨_, (ExecBounded.const (hout.of_le (by omega))).seq
    ((ExecBounded.const hlen).seq ((ExecBounded.store ?_).seq
      ((ExecBounded.const hout).seq (ExecBounded.store ?_))))⟩
  · simpa [Data.set] using (show outBase < B by omega)
  · simpa [Data.set] using hB

private theorem emit_tree_lengths_bounded {W B r levelCount : ℕ} {x : Data r}
    (depths : List ℕ) (levelBase outBase : ℕ) (bank : Fin 4 → Fin r)
    (hbank : Function.Injective bank) (hdepth : ∀ depth ∈ depths, depth < levelCount)
    (hseparate : levelBase + 3 * levelCount ≤ outBase)
    (hfit : Fits W (outBase + (1 + 3 * depths.length) + 1))
    (hB : outBase + (1 + 3 * depths.length) < B) :
    ∃ y, ExecBounded W B (emitTreeLengthsCode depths levelBase outBase bank) x y
      (12 * depths.length + 5) := by
  obtain ⟨z, hz⟩ := emit_tree_length_header_bounded (B := B) (outBase := outBase)
    (length := 1 + 3 * depths.length) (x.comap bank)
    (hfit.of_le (by omega)) (hfit.of_le (by omega)) (by omega)
  obtain ⟨u, hu⟩ := append_fixed_copies_bounded (treeLengthSources depths levelBase)
    (dst := outBase + 2) hz
    (fun a ha =>
      have hlt := treeLengthSource_lt hdepth hseparate ha
      ⟨hfit.of_le (by omega), by omega⟩)
    (by rw [treeLengthSources_length]; exact hfit.of_le (by omega))
    (by rw [treeLengthSources_length]; omega)
  obtain ⟨m, hm, he⟩ := hu
  refine ⟨u.extend bank x, ⟨m, ?_, TreeMain.execBoundedExact_rename hbank he⟩⟩
  rw [treeLengthSources_length] at hm
  omega

private def sumStoredLengthsCode (base : ℕ) : ℕ → Code Basis.standard 20
  | 0 => .op (.copy 16 16)
  | len + 1 =>
    .seq (.op (.const 17 base)) <|
    .seq (.op (.load 18 17)) <|
    .seq (.op (.bin .add 16 16 18)) (sumStoredLengthsCode (base + 1) len)

private theorem sum_stored_lengths_bounded {W B base : ℕ} (x : Data 20) (ls : List ℕ)
    (hvalues : Block.HoldsList base ls x.mem) (hfit : Fits W (x.regs 16 + ls.sum))
    (hfitAddr : Fits W (base + ls.length)) (hB : base + ls.length ≤ B) :
    ∃ y, ExecBounded W B (sumStoredLengthsCode base ls.length) x y (3 * ls.length + 1) ∧
      y.mem = x.mem ∧ y.regs 0 = x.regs 0 ∧ y.regs 16 = x.regs 16 + ls.sum := by
  induction ls generalizing x base with
  | nil =>
    refine ⟨x.set 16 (x.regs 16), ExecBounded.copy, rfl, ?_, ?_⟩ <;> simp [Data.set]
  | cons len ls ih =>
    obtain ⟨hhead, htail⟩ := Block.holdsList_cons_iff.mp hvalues
    let x₁ := x.set 17 base
    let x₂ := x₁.set 18 len
    let x₃ := x₂.set 16 (x.regs 16 + len)
    have h₁ : ExecBounded (B := Basis.standard) W B (.op (.const 17 base)) x x₁ 1 :=
      ExecBounded.const (hfitAddr.of_le (by omega))
    have h₂ : ExecBounded (B := Basis.standard) W B (.op (.load 18 17)) x₁ x₂ 1 := by
      have hsrc : x₁.regs 17 < B := by simpa [x₁, Data.set] using
        (show base < B by simp only [List.length_cons] at hB; omega)
      have hload : x₁.mem (x₁.regs 17) = len := by simpa [x₁, Data.set] using hhead
      simpa only [x₂, hload] using (ExecBounded.load (B := Basis.standard) (w := W) (d := 18) hsrc)
    have hstepFits : Fits W (x.regs 16 + len) := hfit.of_le (by simp)
    have h₃ : ExecBounded (B := Basis.standard) W B (.op (.bin .add 16 16 18)) x₂ x₃ 1 := by
      have he : BinOp.add.eval (x₂.regs 16) (x₂.regs 18) = x.regs 16 + len := by
        simp [x₁, x₂, BinOp.eval, Data.set]
      simpa only [he, x₃] using
        (ExecBounded.bin (x := x₂) (f := .add) (d := 16) (i := 16) (j := 18)
          (w := W) (L := B) (he.symm ▸ hstepFits))
    have hregs : x₃.regs 16 = x.regs 16 + len := by simp [x₃, Data.set]
    have hmem : x₃.mem = x.mem := rfl
    have hadd : base + 1 + ls.length = base + (len :: ls).length := by simp; omega
    have hfitTail : Fits W (x₃.regs 16 + ls.sum) := by
      rwa [hregs, Nat.add_assoc, ← List.sum_cons]
    obtain ⟨y, hy, hyM, hy0, hy16⟩ := ih x₃ (hmem.symm ▸ htail) hfitTail
      (hadd.symm ▸ hfitAddr) (hadd.symm ▸ hB)
    refine ⟨y, ?_, hyM.trans hmem, ?_, ?_⟩
    · exact (h₁.seq (h₂.seq (h₃.seq hy))).mono (by simp; omega)
    · simpa [x₃, x₂, x₁, Data.set] using hy0
    · rwa [hregs, Nat.add_assoc, ← List.sum_cons] at hy16

private def compactStoredLengthsCode (outBase : ℕ) (servers : ℕ) : Code Basis.standard 20 :=
  let storageBase := outBase + 2 + 2 * servers
  .seq (.op (.const 16 0)) <|
  .seq (sumStoredLengthsCode storageBase servers) <|
  .seq (.op (.const 17 storageBase)) <|
  .seq (.op (.store 17 16)) <|
  .seq (.op (.const 18 (2 + 2 * servers))) <|
       (.op (.store 0 18))

private theorem compact_stored_lengths_bounded {W B outBase servers : ℕ} (x : Data 20)
    (client stored : List ℕ) (hclient : client.length = 1 + 2 * servers)
    (hstored : stored.length = servers) (hptr : x.regs 0 = outBase)
    (hlist : Block.HoldsList (outBase + 1) (client ++ stored) x.mem)
    (hfit : Fits W (outBase + 2 + 3 * servers)) (hB : outBase + 2 + 3 * servers < B)
    (hsumFits : Fits W stored.sum) :
    ∃ y, ExecBounded W B (compactStoredLengthsCode outBase servers) x y (3 * servers + 6) ∧
      y.regs 0 = outBase ∧ outputList y.mem outBase = client ++ [stored.sum] := by
  let storageBase := outBase + 2 + 2 * servers
  have hstorageBase : outBase + 1 + client.length = storageBase := by simp [storageBase, hclient]; omega
  obtain ⟨hc, hs⟩ := Block.holdsList_append_iff.mp hlist
  rw [hstorageBase] at hs
  let x₁ := x.set 16 0
  have h₁ : ExecBounded (B := Basis.standard) W B (.op (.const 16 0)) x x₁ 1 :=
    ExecBounded.const (hfit.of_le (Nat.zero_le _))
  obtain ⟨x₂, h₂, h₂mem, h₂out, h₂sum⟩ := sum_stored_lengths_bounded (B := B) x₁ stored hs
    (by simpa [x₁, Data.set] using hsumFits)
    (hfit.of_le (by simp only [storageBase, hstored]; omega))
    (by simp only [storageBase, hstored]; omega)
  have h₂sum' : x₂.regs 16 = stored.sum := by simpa [x₁, Data.set] using h₂sum
  have h₂out' : x₂.regs 0 = outBase := by simpa [x₁, Data.set, hptr] using h₂out
  let x₃ := x₂.set 17 storageBase
  let x₄ := x₃.write storageBase stored.sum
  let x₅ := x₄.set 18 (2 + 2 * servers)
  let y := x₅.write outBase (2 + 2 * servers)
  have h₃ : ExecBounded (B := Basis.standard) W B (.op (.const 17 storageBase)) x₂ x₃ 1 :=
    ExecBounded.const (hfit.of_le (by dsimp [storageBase]; omega))
  have h₄ : ExecBounded (B := Basis.standard) W B (.op (.store 17 16)) x₃ x₄ 1 := by
    have ha : x₃.regs 17 = storageBase := by simp [x₃, Data.set]
    have hv : x₃.regs 16 = stored.sum := by simp [x₃, Data.set, h₂sum']
    simpa only [ha, hv, x₄] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := B) (x := x₃) (s := 16) (a := 17) (ha.symm ▸ (show storageBase < B by dsimp [storageBase]; omega)))
  have h₅ : ExecBounded (B := Basis.standard) W B (.op (.const 18 (2 + 2 * servers))) x₄ x₅ 1 :=
    ExecBounded.const (hfit.of_le (by omega))
  have h₅out : x₅.regs 0 = outBase := by simp [x₅, x₄, x₃, Data.set, Data.write, h₂out']
  have h₅val : x₅.regs 18 = 2 + 2 * servers := by simp [x₅, Data.set]
  have hy : ExecBounded (B := Basis.standard) W B (.op (.store 0 18)) x₅ y 1 := by
    simpa only [h₅out, h₅val, y] using
      (ExecBounded.store (B := Basis.standard) (w := W) (L := B) (x := x₅) (s := 18) (a := 0) (h₅out.symm ▸ (show outBase < B by omega)))
  refine ⟨y, ?_, h₅out, outputList_eq_iff.mpr ⟨?_, ?_⟩⟩
  · have h₂' : ExecBounded W B (sumStoredLengthsCode storageBase servers) x₁ x₂
        (3 * servers + 1) := by rwa [hstored] at h₂
    exact (h₁.seq (h₂'.seq (h₃.seq (h₄.seq (h₅.seq hy))))).mono (by omega)
  · simp [y, Data.write, hclient]
    omega
  · have hyMem : y.mem = Function.update
        (Function.update x.mem storageBase stored.sum) outBase (2 + 2 * servers) := by
      simp [y, x₅, x₄, x₃, x₁, Data.set, Data.write, h₂mem]
    apply (hc.append_one stored.sum).frame
    intro a ha _
    rw [hyMem, Function.update_of_ne (by omega), hstorageBase]

private theorem storage_bits_step_le {J jStar level : ℕ}
    (hStage : (level + 2) * jStar ≤ J) :
    storageBits J jStar level ≤ storageBits J jStar (level + 1) := by
  let k := lagrangeQueryCap jStar
  have hk : 1 ≤ k := by simp [k, lagrangeQueryCap]
  have hwidth : jStar + 1 ≤ lagrangeWidth jStar := by
    have := Nat.lt_two_pow_self (n := jStar + 1)
    unfold lagrangeWidth
    omega
  have hAlphabet : alphabetBits jStar level + jStar ≤ alphabetBits jStar (level + 1) := by
    let a := alphabetBits jStar level
    have ha : 1 ≤ a := Nat.pow_pos (by omega)
    change a + jStar ≤ lagrangeWidth jStar ^ (level + 1)
    rw [pow_succ]
    change a + jStar ≤ a * lagrangeWidth jStar
    calc
      a + jStar ≤ a + a * jStar := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ ha) _
      _ = a * (jStar + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ ≤ a * lagrangeWidth jStar := Nat.mul_le_mul_left _ hwidth
  have hExponent : alphabetBits jStar level * k + jStar ≤ alphabetBits jStar (level + 1) * k := by
    calc
      _ ≤ alphabetBits jStar level * k + jStar * k :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hk) _
      _ = (alphabetBits jStar level + jStar) * k := by rw [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hAlphabet
  have hSummary : summaryLength jStar (2 ^ alphabetBits jStar level) * 2 ^ jStar ≤
      summaryLength jStar (2 ^ alphabetBits jStar (level + 1)) := by
    unfold summaryLength
    rw [Nat.mul_assoc, ← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hExponent)
  have hBlocks : truncationBlocks (J - level * jStar) jStar =
      2 ^ jStar * truncationBlocks (J - (level + 1) * jStar) jStar := by
    unfold truncationBlocks
    rw [← pow_add]
    congr 1
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.add_mul] at hStage
    omega
  unfold storageBits
  apply Nat.add_le_add
  · exact Nat.le_add_right _ _
  · rw [hBlocks, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hSummary

/-- The storage width is monotone up to a level where the tree cutoff is admissible. -/
theorem storage_bits_le_of_le {J jStar level last : ℕ}
    (hlevel : level ≤ last) (hStage : (last + 1) * jStar ≤ J) :
    storageBits J jStar level ≤ storageBits J jStar last := by
  induction last with
  | zero =>
    have : level = 0 := by omega
    subst level
    rfl
  | succ last ih =>
    by_cases h : level ≤ last
    · exact (ih h ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hStage)).trans
        (storage_bits_step_le hStage)
    · have : level = last + 1 := by omega
      subst level
      rfl

open private exists_leaf_depth_eq_height from DesignPIR.Lib.TreeServers.LengthBounds

private theorem tree_dlen_eq_sum {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    (TREE n t jStar hn ht hStar hJ).dlen =
      ∑ b, (treeLegacy n t jStar hn ht hStar hJ).dlen b :=
  rfl

/-- The common storage length dominates every parent level needed by the lengths routine. -/
theorem storage_length_le_tree {n t jStar level : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hLevel : level < (tree t).height) :
    2 ^ storageBits (firstTreeStage n) jStar level ≤ (TREE n t jStar hn ht hStar hJ).dlen := by
  obtain ⟨leaf, hleaf⟩ := exists_leaf_depth_eq_height (tree t)
  let b := (leaves t).symm leaf
  have hb : treeParentLevel b + 1 = (tree t).height := by
    rw [← tree_leafDepth ht b]
    simpa only [b, Equiv.apply_symm_apply] using hleaf
  have hStage : (treeParentLevel b + 1) * jStar ≤ firstTreeStage n := by
    rw [hb]
    exact ((Nat.mul_le_mul_right _ (tree_height_le t)).trans hJ.le)
  have hstorage : (treeLegacy n t jStar hn ht hStar hJ).dlen b =
      2 ^ storageBits (firstTreeStage n) jStar (treeParentLevel b) := by
    rw [treeLegacy_storageLength, timingTreeLeafStorage, stored_length_eq_two_pow]
  rw [tree_dlen_eq_sum]
  calc
    _ ≤ 2 ^ storageBits (firstTreeStage n) jStar (treeParentLevel b) :=
      Nat.pow_le_pow_right (by decide) (storage_bits_le_of_le (by omega) hStage)
    _ = _ := hstorage.symm
    _ ≤ _ := Finset.single_le_sum (f := fun b => (treeLegacy n t jStar hn ht hStar hJ).dlen b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)

/-- A coefficient fixed by the server count and cutoff covers the square of communication. -/
theorem comm_plus_one_sq_linear (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∃ K : ℕ, ∀ n (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm + 1) ^ 2 ≤ K * n := by
  classical
  let r := Nat.clog 2 (t + 1)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (DepirT.eventually_two_rpow_loglog_pow_le (2 * r + 1) (DepirT.commCoefficient r jStar)
      (ε := 1 / 2) (by norm_num))
  let N := max 4 M
  let d (n : ℕ) : ℕ := if hn : 2 ≤ n then
    if hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n then
      ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm + 1) ^ 2 else 0 else 0
  let K := max 4 ((Finset.range N).sup d)
  refine ⟨K, fun n hn hJ => ?_⟩
  let C := (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm
  by_cases hlarge : N ≤ n
  · have h4 : 4 ≤ n := (le_max_left _ _).trans hlarge
    have hComm : (C : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
      (scheme_comm_le hcounts (treeConfiguration hStar) h4 ht hJ).trans
        (hM n ((le_max_right _ _).trans hlarge))
    have hSq : C ^ 2 ≤ n := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg C) hComm 2
      have hr : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = n := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
          show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
      rw [hr] at h
      exact_mod_cast h
    have hC : 1 ≤ C := (output_count_pos ..).trans
      (level_lengths_le_comm (treeConfiguration hStar) hn ht hJ (level := 0) (Nat.zero_le _)).2
    calc
      (C + 1) ^ 2 ≤ (2 * C) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 4 * n := by rw [mul_pow]; exact Nat.mul_le_mul_left 4 hSq
      _ ≤ K * n := Nat.mul_le_mul_right _ (le_max_left _ _)
  · have hd : d n ≤ (Finset.range N).sup d :=
      Finset.le_sup (f := d) (Finset.mem_range.mpr (by omega))
    rw [show d n = (C + 1) ^ 2 by simp [d, hn, hJ, C]] at hd
    exact (hd.trans (le_max_right _ _)).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- Extend the old tree lengths code with a sum of its per-leaf storage lengths. -/
def commonTreeLengthsCode (t jStar : ℕ) : Code Basis.standard 20 :=
  .seq (treeLengthsCode t jStar) (compactStoredLengthsCode (lengthsOutputBase t) (t + 1))

private theorem stage_le_tree_comm {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    firstTreeStage n ≤ (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm := by
  have h := (level_lengths_le_comm (treeConfiguration hStar) hn ht hJ (level := 0) (Nat.zero_le _)).1
  refine (le_trans ?_ (clog_le_lagrange_width n)).trans h
  rw [TwoClient.first_tree_stage_eq_log_clog hn]
  exact (Nat.log_lt_self 2 (Nat.clog_pos (by decide) (by omega)).ne').le

/-- An admitted word holding the total storage length holds each intermediate table length. -/
theorem tree_dlen_fits_at_level {W n t jStar level : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hLevel : level < (tree t).height) (hStored : Fits W (TREE n t jStar hn ht hStar hJ).dlen) :
    Fits W (2 ^ storageBits (firstTreeStage n) jStar level) :=
  hStored.of_le (storage_length_le_tree hn ht hStar hJ hLevel)

/-- Storage and squared communication bound all of a level's length arithmetic. -/
theorem level_fits_of_comm_sq {W n t jStar level : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hLevel : level < (tree t).height) (hD : Fits W (TREE n t jStar hn ht hStar hJ).dlen)
    (hArgs : Fits W ((2 ^ jStar + 2) *
      ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm + 1) ^ 2)) :
    LevelFits W (firstTreeStage n) jStar level := by
  let J := firstTreeStage n
  let C := (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm
  let N := targetLength J jStar level
  let Q := targetLength J jStar (level + 1)
  let R := outputCount J jStar (level + 1)
  let A := TreeClient.maskLength N (answerCap J jStar level)
  have hN : N ≤ C := (level_lengths_le_comm (treeConfiguration hStar) hn ht hJ hLevel.le).1
  obtain ⟨hQ, hR⟩ := level_lengths_le_comm (treeConfiguration hStar) hn ht hJ hLevel
  change Q ≤ C at hQ
  change R ≤ C at hR
  have hA : A ≤ C := (show A ≤ R from Nat.le_mul_of_pos_left A (output_count_pos J jStar level)).trans hR
  have hJ_C : J ≤ C := stage_le_tree_comm hn ht hStar hJ
  have hSq : Fits W ((C + 1) ^ 2) := hArgs.of_le (Nat.le_mul_of_pos_left _ (by positivity))
  have hProd (k : ℕ) (hk : k ≤ C) : Fits W (k * (N + 1)) := by
    apply hSq.of_le
    rw [pow_two]
    exact Nat.mul_le_mul (hk.trans (Nat.le_succ _)) (Nat.succ_le_succ hN)
  refine ⟨tree_dlen_fits_at_level hn ht hStar hJ hLevel hD, ?_, hProd Q hQ, hProd A hA,
    hSq.of_le (hR.trans ?_)⟩
  · exact hArgs.of_le (Nat.mul_le_mul (Nat.add_le_add_right (selectorDegree_le ..) _)
      (Nat.pow_le_pow_left (Nat.succ_le_succ hJ_C) _))
  · calc
      C ≤ C + 1 := Nat.le_succ _
      _ ≤ (C + 1) ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

set_option maxHeartbeats 1400000 in
private theorem common_tree_lengths_bounded {W B n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hInput : Fits W (2 * n)) (hStage : Fits W (firstTreeStage n))
    (hAddr : lengthsWordBound t + 2 ≤ B) (hWord : Fits W (lengthsWordBound t + 1))
    (hSeed : Fits W (t * (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm))
    (hDlen : Fits W (TREE n t jStar hn ht hStar hJ).dlen)
    (hArgs : Fits W ((2 ^ jStar + 2) *
      ((treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm + 1) ^ 2)) :
    ∃ y, ExecBounded W B (commonTreeLengthsCode t jStar) (.init [n]) y
        (treeLengthsTime n t jStar + (3 * (t + 1) + 6)) ∧
      outputList y.mem (y.regs 0) = commonSchemeLengths (TREE n t jStar hn ht hStar hJ) ∧
      y.regs 0 + (commonSchemeLengths (TREE n t jStar hn ht hStar hJ)).length < B := by
  let J := firstTreeStage n
  let counts := depthWeights (tree t)
  let P := treeLegacy n t jStar hn ht hStar hJ
  let C := TREE n t jStar hn ht hStar hJ
  have hWordDef : lengthsWordBound t = lengthsOutputBase t + (1 + 3 * (t + 1)) := rfl
  obtain ⟨x, hx, h0, h1, h2, h3, h16⟩ := lengths_setup_bounded hn hInput
    (show 1 < B by rw [hWordDef] at hAddr; omega)
  have hstage : (0 + counts.length) * jStar ≤ J := by
    simp only [counts, depth_weights_length, Nat.zero_add]
    exact ((Nat.mul_le_mul_right _ (tree_height_le t)).trans hJ.le)
  have hvalues (i : ℕ) (hi : i < counts.length) : LevelFits W J jStar (0 + i) := by
    simpa only [Nat.zero_add] using level_fits_of_comm_sq hn ht hStar hJ
      (by simpa only [counts, depth_weights_length] using hi) hDlen hArgs
  have hcount (k : ℕ) (hk : k ∈ counts) : Fits W k :=
    hWord.of_le ((count_weight_le hk).trans (by rw [hWordDef]; omega))
  have hTableEnd : lengthsLevelBase + 3 * (0 + counts.length) = lengthsOutputBase t := by
    simp only [counts, depth_weights_length, Nat.zero_add, lengthsOutputBase]
  have hfitSeed : Fits W (x.regs 16 + weightedSeed J jStar counts 0) := by
    rw [h16, Nat.zero_add]
    dsimp only [counts]
    rw [weighted_seed_eq_seed_length, ← scheme_seedLength (treeConfiguration hStar) hn ht hJ]
    exact hSeed.of_le (scheme_seedLength_le_mul_comm (treeConfiguration hStar) hn ht hJ)
  obtain ⟨z, hz, htable, _, hseed⟩ := length_table_bounded (B := B) counts hstage h0 h1 h2 h3 hStage
    (by rw [hTableEnd]; exact hWord.of_le (by rw [hWordDef]; omega))
    (by rw [hTableEnd]; rw [hWordDef] at hAddr; omega)
    hvalues hcount hfitSeed
  have htable' : ∀ i < (tree t).height, ∀ tag : Fin 3,
      z.mem (lengthsLevelBase + 3 * i + tag.val) = levelValues J jStar i tag := by
    intro i hi tag
    have hi' : i < counts.length := by simpa only [counts, depth_weights_length] using hi
    simpa only [Nat.zero_add] using htable i hi' tag
  have hdepth : ∀ level ∈ leafParentDepths t, level < (tree t).height := by
    intro level hlevel
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hlevel
    have hb := leaf_depth_le_height (tree t) (leaves t b)
    rw [tree_leafDepth ht b] at hb
    exact Nat.lt_of_succ_le hb
  have hEmitFit : Fits W (lengthsOutputBase t + (1 + 3 * (leafParentDepths t).length)) :=
    hWord.of_le (by rw [leaf_parent_depths_length, hWordDef]; omega)
  obtain ⟨u, hu, _, hptr, _, hwords, _, _⟩ := emitTreeLengthsCode_exec
    (x := z) (leafParentDepths t) lengthsLevelBase (lengthsOutputBase t) emitBank
    (fun i => targetLength J jStar (i + 1)) (fun i => outputCount J jStar (i + 1))
    (fun i => 2 ^ storageBits J jStar i) (by decide) hdepth htable' le_rfl hEmitFit
  obtain ⟨u', hu'⟩ := emit_tree_lengths_bounded (x := z) (B := B)
    (leafParentDepths t) lengthsLevelBase (lengthsOutputBase t) emitBank (by decide) hdepth le_rfl
    (by rwa [leaf_parent_depths_length, ← hWordDef])
    (by rw [leaf_parent_depths_length, ← hWordDef]; omega)
  have heq := execWithin_end_eq hu.within hu'
  subst u'
  have hout : treeLengthPayload (leafParentDepths t)
      (fun i => targetLength J jStar (i + 1)) (fun i => outputCount J jStar (i + 1))
      (fun i => 2 ^ storageBits J jStar i) (z.regs (emitBank 0)) = schemeLengths P := by
    change treeLengthPayload (leafParentDepths t)
      (fun i => targetLength J jStar (i + 1)) (fun i => outputCount J jStar (i + 1))
      (fun i => 2 ^ storageBits J jStar i) (z.regs 16) = _
    rw [hseed, h16, Nat.zero_add]
    exact length_payload_eq Legacy.lem_depir_tree (treeConfiguration hStar) hn ht hJ
  rw [hout] at hwords
  have hCompactEnd : lengthsOutputBase t + 2 + 3 * (t + 1) = lengthsWordBound t + 1 := by
    rw [hWordDef]; omega
  have hSum : (List.ofFn P.dlen).sum = C.dlen := by
    rw [List.sum_ofFn, tree_dlen_eq_sum]
  have hBound : lengthsOutputBase t + 2 + 3 * (t + 1) < B := by
    rw [hCompactEnd]
    omega
  obtain ⟨y, hy, hyPtr, hyOut⟩ := compact_stored_lengths_bounded u (clientLengths P)
    (List.ofFn P.dlen) (by simp [clientLengths]; omega) (by simp) hptr hwords
    (by rwa [hCompactEnd]) hBound (hSum.symm ▸ hDlen)
  have hOut : commonSchemeLengths C = clientLengths P ++ [C.dlen] := rfl
  simp only [hSum, ← hOut] at hyOut
  refine ⟨y, ?_, by rwa [hyPtr], ?_⟩
  · exact ((hx.seq (hz.seq hu')).seq hy).mono (by
      simp only [treeLengthsTime, counts, J, leaf_parent_depths_length]; omega)
  · rw [hyPtr, hOut]
    simp only [List.length_append, List.length_nil, clientLengths, List.length_cons,
      List.length_ofFn]
    omega

private theorem common_tree_lengths_time_le {n t jStar : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hStar : 1 ≤ jStar) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n) :
    treeLengthsTime n t jStar + (3 * (t + 1) + 6) + 1 ≤
      200 * (t * (2 ^ jStar * firstTreeStage n ^ 2) *
        (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm) := by
  let J := firstTreeStage n
  let C := (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm
  let B := 2 ^ jStar * J ^ 2
  have h1J : 1 ≤ J := by omega
  have hB : 1 ≤ B := Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow 2 J h1J)
  have hC : 1 ≤ C := (output_count_pos J jStar 0).trans
    (level_lengths_le_comm (treeConfiguration hStar) hn ht hJ (level := 0) (Nat.zero_le _)).2
  have hT := stage_steps_le_comm (treeConfiguration hStar) hn ht hJ
  have hTable := (length_table_time_le (jStar := jStar) h1J (depthWeights (tree t)) 0).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (70 * B)
      (by simpa only [depth_weights_length] using tree_height_le_t t)) 1)
  have hCt : C ≤ t * B * C := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hB)
  have hBt : t * B ≤ t * B * C := Nat.le_mul_of_pos_right _ hC
  have ht' : t ≤ t * B * C := (Nat.le_mul_of_pos_right _ hB).trans hBt
  have hone : 1 ≤ t * B * C := (show 1 ≤ t by omega).trans ht'
  change TwoClient.stageSteps n ≤ 25 * C at hT
  unfold treeLengthsTime
  change TwoClient.stageSteps n + 7 + lengthTableTime J jStar (depthWeights (tree t)) 0 +
    (12 * (t + 1) + 5) + (3 * (t + 1) + 6) + 1 ≤ 200 * (t * B * C)
  rw [show 70 * B * t = 70 * (t * B) by ac_rfl] at hTable
  omega

private theorem stored_address_nat (n dlen K : ℕ) :
    storedAddressBound n dlen (K : ℝ) = K * (n + dlen) := by
  rw [storedAddressBound, ← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]

set_option maxHeartbeats 1000000 in
/-- The structured lengths witness can be sequenced after a finite branch guard.
Its address and instruction bounds include the final output and halt. -/
theorem tree_lengths_exec_for (hcounts : Statements.lem_depir_counts)
    {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    ∃ Kaddr : ℕ, ∀ {n : ℕ} (hn : 2 ≤ n)
      (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
      let P := TREE n t jStar hn ht hStar hJ
      let B := Kaddr * (n + P.dlen)
      ∀ W, n + B ≤ 2 ^ W →
        ∃ y m, ExecBoundedExact W B (commonTreeLengthsCode t jStar) (.init [n]) y m ∧
          m + 1 ≤ 200 * (t * (2 ^ jStar * firstTreeStage n ^ 2) * P.toPIRScheme.comm) ∧
          outputList y.mem (y.regs 0) = commonSchemeLengths P ∧
          y.regs 0 + (commonSchemeLengths P).length < B := by
  obtain ⟨K, hK⟩ := comm_plus_one_sq_linear hcounts ht hStar
  let Kcalc := (2 ^ jStar + t + 4) * K
  let Kaddr := lengthsWordBound t + 2 + Kcalc + 2
  refine ⟨Kaddr, ?_⟩
  intro n hn hJ
  dsimp only
  intro W hW
  let P := TREE n t jStar hn ht hStar hJ
  let C := (treeLegacy n t jStar hn ht hStar hJ).toPIRScheme.comm
  let B := Kaddr * (n + P.dlen)
  change n + B ≤ 2 ^ W at hW
  have hB : B = Kaddr * (n + P.dlen) := rfl
  have hSize : Kaddr ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hBound : lengthsWordBound t + 2 ≤ B := (show lengthsWordBound t + 2 ≤ Kaddr by
    dsimp only [Kaddr]; omega).trans hSize
  have hCalc : Kcalc * n ≤ B := by
    rw [hB]
    exact Nat.mul_le_mul (by dsimp only [Kaddr]; omega) (Nat.le_add_right _ _)
  have hIn : 2 * n ≤ B := by
    rw [hB]
    exact Nat.mul_le_mul (by dsimp only [Kaddr]; omega) (Nat.le_add_right _ _)
  have hStorage : P.dlen ≤ B := by
    rw [hB]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by dsimp only [Kaddr]; omega))
  have hSquare : (C + 1) ^ 2 ≤ K * n := hK n hn hJ
  have hCommSq : C ≤ (C + 1) ^ 2 := by
    rw [pow_two]
    exact (Nat.le_succ C).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have fit (v : ℕ) (hv : v ≤ B) : Fits W v :=
    RAddr.fits_of_address_admission (n := n) (B := B) hW (by omega)
  have hFitCalc (k : ℕ) (hk : k ≤ 2 ^ jStar + t + 4) : Fits W (k * (C + 1) ^ 2) := by
    apply fit
    calc
      k * (C + 1) ^ 2 ≤ (2 ^ jStar + t + 4) * (K * n) := Nat.mul_le_mul hk hSquare
      _ = Kcalc * n := by dsimp only [Kcalc]; rw [Nat.mul_assoc]
      _ ≤ _ := hCalc
  have hFitArgs := hFitCalc (2 ^ jStar + 2) (by omega)
  have hFitSeed : Fits W (t * C) :=
    (hFitCalc t (by have := Nat.zero_le (2 ^ jStar); omega)).of_le (Nat.mul_le_mul_left _ hCommSq)
  have hFitStage : Fits W (firstTreeStage n) := hFitArgs.of_le
    ((stage_le_tree_comm hn ht hStar hJ).trans (hCommSq.trans
      (Nat.le_mul_of_pos_left _ (by positivity))))
  obtain ⟨y, ⟨m, hm, he⟩, hOut, hEnd⟩ :=
    common_tree_lengths_bounded hn ht hStar hJ (fit _ hIn) hFitStage hBound
      (fit _ (by omega)) hFitSeed (fit _ hStorage) hFitArgs
  have hTime := common_tree_lengths_time_le hn ht hStar hJ
  rw [TREE_toPIRScheme]
  exact ⟨y, m, he, (Nat.add_le_add_right hm 1).trans hTime, hOut, hEnd⟩

/-- One uniform program returns the complete dimensions of the common tree, including its
single total storage length, in the absolute allowance for the lengths role. -/
theorem tree_lengths_for (hcounts : Statements.lem_depir_counts) :
    ∃ Klengths : ℝ, ∀ {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar),
      ∃ (Kaddr : ℝ) (rL : ℕ) (pL : Program Basis.standard rL),
        ∀ {n : ℕ} (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n),
          let P := TREE n t jStar hn ht hStar hJ
          LengthsWithinAddressBound pL P (storedAddressBound n P.dlen Kaddr)
            ⌊Klengths * (t : ℝ) * (2 : ℝ) ^ jStar * (firstTreeStage n : ℝ) ^ 2 *
              P.toPIRScheme.comm⌋₊ := by
  refine ⟨200, ?_⟩
  intro t jStar ht hStar
  obtain ⟨Kaddr, hExec⟩ := tree_lengths_exec_for hcounts ht hStar
  refine ⟨(Kaddr : ℝ), 20, (commonTreeLengthsCode t jStar).program 0, ?_⟩
  intro n hn hJ
  let P := TREE n t jStar hn ht hStar hJ
  let B := storedAddressBound n P.dlen (Kaddr : ℝ)
  let T := ⌊(200 : ℝ) * (t : ℝ) * (2 : ℝ) ^ jStar * (firstTreeStage n : ℝ) ^ 2 *
    P.toPIRScheme.comm⌋₊
  change LengthsWithinAddressBound ((commonTreeLengthsCode t jStar).program 0) P B T
  have hB : B = Kaddr * (n + P.dlen) := stored_address_nat ..
  unfold LengthsWithinAddressBound
  apply RAddr.runsWithinAddressBound_of_execBounded 0
  · intro W hW _
    obtain ⟨_, _, _, _, _, hEnd⟩ := hExec hn hJ W (hB ▸ hW)
    have hBpos : 0 < B := by rw [hB]; exact Nat.zero_lt_of_lt hEnd
    have hfit := RAddr.fits_of_address_admission (n := n) (B := B) hW (v := n) (by omega)
    exact ⟨hfit.of_le (by simpa using (show 1 ≤ n by omega)), by simpa using hfit⟩
  · intro W hW _
    rw [hB] at hW ⊢
    obtain ⟨y, m, he, hm, hout, hEnd⟩ := hExec hn hJ W hW
    refine ⟨y, m, he, hm.trans (Nat.le_floor ?_), hout, hEnd⟩
    change ((200 * (t * (2 ^ jStar * firstTreeStage n ^ 2) * P.toPIRScheme.comm) : ℕ) : ℝ) ≤ _
    apply le_of_eq
    push_cast
    ring

end DesignPIR.Lib.RTreeTime
