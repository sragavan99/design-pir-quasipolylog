import DesignPIR.Lib.TreeServers.OnlineLeafScalar
import DesignPIR.Lib.TreeServers.LeafPreparationPrefix

/-! Install the occupied online leaf's stored-read arguments. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeMain TwoServers Classical

set_option autoImplicit false

private abbrev onlineProbeSources {r : ℕ} (bank : Fin 64 → Fin r)
    (component summaryBase summaryCount : Fin r) : Fin 4 → Fin r :=
  ![bank 28, component, summaryBase, summaryCount]

private abbrev onlineProbeDestinations : Fin 4 → Fin 18 := ![0, 1, 11, 12]

/-- Copy the stored payload base, padded component and summary array arguments.
The weight already occupies native register 10. -/
def onlineLeafProbeSetupCode {r : ℕ} (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r)
    (component summaryBase summaryCount : Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  .seq (copyBank (onlineProbeSources bank component summaryBase summaryCount)
    (native ∘ onlineProbeDestinations) (bank 5)) <|
  .seq (.op (.const (native 13) (summaryLength jStar (2 ^ alphabetBits jStar level)))) <|
  .seq (.op (.bin .mul (native 2) (native 12) (native 13)))
    (.op (.bin .shiftLeft (native 2) (bank 5) (native 2)))

private theorem online_leaf_probe_registers_execBounded {r W L jStar level d base size : ℕ}
    (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r) (component summaryBase summaryCount : Fin r)
    (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    (hInputs : ∀ k, native k ≠ component ∧ native k ≠ summaryBase ∧ native k ≠ summaryCount)
    {x : Data r} (hOne : x.regs (bank 5) = 1) (hBase : x.regs summaryBase = base)
    (hCount : x.regs summaryCount = d) (hSize : x.regs component = size)
    (hd : 0 < d) (hFit : Fits W (2 ^ (d * summaryLength jStar (2 ^ alphabetBits jStar level)))) :
    let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
    ∃ y, ExecBounded W L (onlineLeafProbeSetupCode bank native component summaryBase summaryCount jStar level)
        x y 8 ∧ y.regs (native 0) = x.regs (bank 28) ∧ y.regs (native 1) = size ∧
      y.regs (native 2) = 2 ^ (d * μ) ∧ y.regs (native 10) = x.regs (native 10) ∧
      y.regs (native 11) = base ∧ y.regs (native 12) = d ∧ y.regs (native 13) = μ ∧
      y.mem = x.mem ∧ ∀ i, (∀ k, native k ≠ i) → y.regs i = x.regs i := by
  let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
  have hExp : d * μ < W := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right two_pos h)) hFit
  have hBits : Fits W (d * μ) := hExp.trans Nat.lt_two_pow_self
  have hμ : Fits W μ := hBits.of_le (by
    rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ hd)
  have hDest : Function.Injective onlineProbeDestinations := by decide
  have hSources (i j : Fin 4) : onlineProbeSources bank component summaryBase summaryCount i ≠
      (native ∘ onlineProbeDestinations) j := by
    fin_cases i
    · exact (hSep 28 _).symm
    · exact (hInputs _).1.symm
    · exact (hInputs _).2.1.symm
    · exact (hInputs _).2.2.symm
  obtain ⟨a, ha, haMem, haCopy, haKeep⟩ := copyBank_execBounded (B := Basis.standard)
    (onlineProbeSources bank component summaryBase summaryCount) (native ∘ onlineProbeDestinations)
    (bank 5) (hNative.comp hDest) hSources W L x
  have ha0 : a.regs (native 0) = x.regs (bank 28) := haCopy 0
  have ha1 : a.regs (native 1) = size := (haCopy 1).trans hSize
  have ha11 : a.regs (native 11) = base := (haCopy 2).trans hBase
  have ha12 : a.regs (native 12) = d := (haCopy 3).trans hCount
  have ha10 : a.regs (native 10) = x.regs (native 10) :=
    haKeep _ (fun i hi => (show onlineProbeDestinations i ≠ 10 by fin_cases i <;> decide) (hNative hi))
  have haOne : a.regs (bank 5) = 1 := (haKeep _ (fun i => hSep 5 (onlineProbeDestinations i))).trans hOne
  let b := a.set (native 13) μ
  have hb : ExecBounded W L (.op (.const (native 13) μ) : Code Basis.standard r) a b 1 :=
    ExecBounded.const hμ
  have hne {i j : Fin 18} (hij : i ≠ j) : native i ≠ native j := fun he => hij (hNative he)
  have hb13 : b.regs (native 13) = μ := Data.set_regs_self ..
  have hb12 : b.regs (native 12) = d := (Data.set_regs_of_ne (hne (by decide)) _).trans ha12
  have hMul : BinOp.mul.eval (b.regs (native 12)) (b.regs (native 13)) = d * μ := by
    rw [hb12, hb13]
    rfl
  let c := b.set (native 2) (d * μ)
  have hc : ExecBounded W L (.op (.bin .mul (native 2) (native 12) (native 13)) : Code Basis.standard r)
      b c 1 := by
    simpa only [c, hMul] using (ExecBounded.bin (w := W) (L := L) (x := b)
      (d := native 2) (f := .mul) (i := native 12) (j := native 13) (hMul.symm ▸ hBits))
  have hc2 : c.regs (native 2) = d * μ := Data.set_regs_self ..
  have hcOne : c.regs (bank 5) = 1 :=
    (Data.set_regs_of_ne (hSep 5 2).symm _).trans ((Data.set_regs_of_ne (hSep 5 13).symm _).trans haOne)
  let y := c.set (native 2) (2 ^ (d * μ))
  have hShift : BinOp.shiftLeft.eval (c.regs (bank 5)) (c.regs (native 2)) = 2 ^ (d * μ) := by
    rw [hcOne, hc2]
    simp [BinOp.eval, Nat.shiftLeft_eq]
  have hy : ExecBounded W L (.op (.bin .shiftLeft (native 2) (bank 5) (native 2)) : Code Basis.standard r)
      c y 1 := by
    simpa only [y, hShift] using (ExecBounded.bin (w := W) (L := L) (x := c)
      (d := native 2) (f := .shiftLeft) (i := bank 5) (j := native 2) (hShift.symm ▸ hFit))
  have hyInput (i : Fin 18) (h2 : i ≠ 2) (h13 : i ≠ 13) : y.regs (native i) = a.regs (native i) := by
    simp only [y, c, b, Data.set_regs_of_ne (hne h2), Data.set_regs_of_ne (hne h13)]
  have hy13 : y.regs (native 13) = μ := by
    simp only [y, c, Data.set_regs_of_ne (hne (by decide : (13 : Fin 18) ≠ 2)), hb13]
  refine ⟨y, ha.seq (hb.seq (hc.seq hy)),
    (hyInput 0 (by decide) (by decide)).trans ha0, (hyInput 1 (by decide) (by decide)).trans ha1,
    Data.set_regs_self .., (hyInput 10 (by decide) (by decide)).trans ha10,
    (hyInput 11 (by decide) (by decide)).trans ha11, (hyInput 12 (by decide) (by decide)).trans ha12,
    hy13, haMem, ?_⟩
  intro i hi
  have he : y.regs i = a.regs i := by
    simp only [y, c, b, Data.set_regs_of_ne (hi 2).symm, Data.set_regs_of_ne (hi 13).symm]
  exact he.trans (haKeep i (fun k => hi (onlineProbeDestinations k)))

set_option maxHeartbeats 1200000 in
/-- Install the native probe inputs from the decoded component, exact terminal
summaries and already computed decoding weight. -/
theorem online_leaf_probe_setup_execBounded {n jStar level j b W L r base : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r) (component summaryBase summaryCount : Fin r)
    (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    (hInputs : ∀ k, native k ≠ component ∧ native k ≠ summaryBase ∧ native k ≠ summaryCount)
    (stored : Bits (u.leaf cfg h).storedLength)
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hx : LeafScalarFrame (W := W) bank .online (n :: b :: (pack W query ++ pack W stored))
      (onlineLeafFlattenedContribution u cfg h stored query) i x)
    (hW : 0 < W) (hStoredFit : Fits W (2 ^ storageBits (firstTreeStage n) jStar level))
    (hSlot : onlineLeafSlot i.divNat = (u.leafLayout cfg h).componentCoord (κ, p))
    (hComponent : x.regs component = i.divNat.val) (hBase : x.regs summaryBase = base)
    (hCount : x.regs summaryCount = truncationBlocks j jStar)
    (hFit : Fits W (base + truncationBlocks j jStar)) (hBelow : base + truncationBlocks j jStar ≤ L)
    (hWords : ∀ ν : Fin (truncationBlocks j jStar), x.mem (base + ν.val) =
      wordOfBits (onlineLeafTerminalSummaries u cfg h query κ p ν))
    (hWeight : let (o, s) := (u.leafLayout cfg h).answerCoord.symm i.modNat
      x.regs (native 10) = (u.task.decodingCoefficient u.arity_le u.diamond o κ
        (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s.val).val) :
    ∃ y, ExecBounded W L (onlineLeafProbeSetupCode bank native component summaryBase summaryCount jStar level) x y 8 ∧
      LeafScalarFrame (W := W) bank .online (n :: b :: (pack W query ++ pack W stored))
        (onlineLeafFlattenedContribution u cfg h stored query) i y ∧
      OnlineLeafOccupied (W := W) (L := L) u cfg h bank native query i y ∧
      y.mem = x.mem ∧ ∀ reg, (∀ k, native k ≠ reg) → y.regs reg = x.regs reg := by
  let J := firstTreeStage n
  let d := truncationBlocks j jStar
  let μ := summaryLength jStar (2 ^ alphabetBits jStar level)
  let layout := u.leafLayout cfg h
  have hα : Fintype.card u.Alphabet = 2 ^ alphabetBits jStar level :=
    u.alphabet_card.trans (congrArg (2 ^ ·) (alphabet_bits_eq J jStar level))
  have hRSize : Fits W (2 ^ (d * μ)) := by
    apply hStoredFit.of_le
    apply Nat.pow_le_pow_right two_pos
    have hd : d = truncationBlocks (J - level * jStar) jStar :=
      congrArg (fun stage => truncationBlocks stage jStar) u.stage_eq
    change d * μ ≤ componentBits J jStar (level + 1) +
      μ * truncationBlocks (J - level * jStar) jStar
    rw [hd, Nat.mul_comm (truncationBlocks (J - level * jStar) jStar) μ]
    exact Nat.le_add_left _ _
  obtain ⟨y, hy, hy0, hy1, hy2, hy10, hy11, hy12, hy13, hyMem, hyRegs⟩ :=
    online_leaf_probe_registers_execBounded bank native component summaryBase summaryCount hNative hSep hInputs
      hx.fold_regs.increment_eq hBase hCount hComponent (Nat.two_pow_pos _) hRSize
  have hyFrame := hx.frame_scratch hW (fun k _ => hyRegs _ (hSep k)) (fun a _ => congrFun hyMem a)
  have hyBase : y.regs (native 0) = y.regs (bank 28) :=
    hy0.trans (hyRegs _ (hSep 28)).symm
  refine ⟨y, hy, hyFrame, ?_, hyMem, hyRegs⟩
  unfold OnlineLeafOccupied
  let o := (layout.answerCoord.symm i.modNat).1
  let s := (layout.answerCoord.symm i.modNat).2
  have hAns : layout.answerCoord.symm i.modNat = (o, s) := rfl
  change (let (o, s) := layout.answerCoord.symm i.modNat; _) at hWeight ⊢
  rw [hAns] at hWeight ⊢
  have hExp : d * μ < W := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_right two_pos h)) hRSize
  refine ⟨κ, p, hSlot, hyBase, ?_⟩
  refine ⟨hy1.trans (congrArg Fin.val hSlot), ?_, hy10.trans hWeight, hy12, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hα]
    exact hy2
  · rw [hα]
    exact hy13
  · change Fits W (y.regs (native 11) + d)
    rwa [hy11]
  · change y.regs (native 11) + d ≤ L
    rwa [hy11]
  · rw [hα, Nat.mul_comm]
    exact hExp.trans Nat.lt_two_pow_self
  · rw [hα, Nat.mul_comm]
    exact hExp.le
  · intro ν
    change y.mem (y.regs (native 11) + ν.val) = _
    rw [hy11, hyMem]
    simpa only [leafSummaryCode_val, wordOfBits] using hWords ν

/-- The prefix's validity flag identifies the occupied online component slot. -/
theorem online_leaf_prefix_occupied_iff {n jStar level j r H span : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {u : TaskAt n (firstTreeStage n) jStar level j} (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hPrefix : LeafPreparedComponent decoder header H (firstTreeStage n) jStar (level + 1)
      i.divNat.val span trunc hStar origin x) :
    x.regs (decoder 94) = 1 ↔
      onlineLeafSlot i.divNat ∈ Set.range (u.leafLayout (configuration tower trunc hStar) hj).componentCoord :=
  hPrefix.occupied_iff tower trunc hStar hj hu i.divNat

end DesignPIR.Lib.TreeServers
