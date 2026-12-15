import DesignPIR.Lib.TreeServers.LeafPreparationComposition

/-! Component preparation using the concrete fitted operands of the common-string input. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit TreeBuild TreeMain TreeServers TwoServers
open private online_leaf_probe_registers_execBounded from DesignPIR.Lib.TreeServers.OnlineLeafProbeSetup

/-- The scalar state is framed on both paths. On the occupied path, its exact
typed component index is available to the continuation. -/
theorem online_leaf_preparation_execBounded
    {r W L n jStar level j maxDepth T : ℕ} (banks : LeafPreparationBanks r)
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    {u : TaskAt n (firstTreeStage n) jStar level j} (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    {mode : ServerSetupMode} {input : List ℕ} {value : ℕ → Contribution (answerLeafLength n jStar level)}
    (occupied : Code Basis.standard r)
    (ready : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level) → Data r → Prop)
    (hStage : (level + 1) * jStar < firstTreeStage n) (hW : 0 < W)
    (hJFit : Fits W (firstTreeStage n)) (hCompFit : Fits W (answerLeafComponents n jStar level))
    (hLagrange : lagrangeWidth (firstTreeStage n) < W) (hField : stageFieldDegree (firstTreeStage n) < W)
    (hShift : ∀ i : Fin (level + 1),
      Fits W (alphabetBits jStar i.val * lagrangeWidth (firstTreeStage n - i.val * jStar)))
    (hSize : answerScratchSliceCount maxDepth ≤ n) (hFit : Fits W L) :
    let J := firstTreeStage n
    let H := answerLeafScratchBase mode W n jStar level
    let span := n / answerScratchSliceCount maxDepth
    let cfg := configuration tower trunc hStar
    H + n ≤ L →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    J + 1 ≤ span →
    (∀ i origin x, LeafScalarFrame (W := W) banks.fold mode input value i x →
      x.regs banks.component = i.divNat.val →
      LeafPreparedComponent (leafPreparationDecoderBank banks) (leafPreparationHeaderBank banks)
        H J jStar (level + 1) i.divNat.val span trunc hStar origin x →
      x.regs (leafPreparationValidityReg banks) = 1 →
      ∀ (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j hj).labels),
        onlineLeafSlot i.divNat = (u.leafLayout cfg hj).componentCoord (κ, p) →
        ∃ y, ExecBounded W L occupied x y T ∧ LeafScalarFrame (W := W) banks.fold mode input value i y ∧
          y.regs (leafPreparationValidityReg banks) = 1 ∧ ready i y) →
    ∀ i x, LeafScalarFrame (W := W) banks.fold mode input value i x →
      x.regs banks.component = i.divNat.val →
      ∃ y, ExecBounded W L (leafPreparationCode banks jStar level maxDepth occupied) x y
          (leafPreparationPrefixTime J (level + 1) (leafPreparationAncestorTime J) + T + 3) ∧
        LeafScalarFrame (W := W) banks.fold mode input value i y ∧
        (y.regs (leafPreparationValidityReg banks) = 1 → ready i y) ∧
        (y.regs (leafPreparationValidityReg banks) ≠ 1 →
          onlineLeafSlot i.divNat ∉ Set.range (u.leafLayout cfg hj).componentCoord) := by
  dsimp only
  intro hEnd hCompRoom hStageRoom hOccupied i x hx hComponent
  obtain ⟨z, hz, hzFrame, hzComponent, hzPrepared⟩ := leaf_preparation_prefix_execBounded
    (maxDepth := maxDepth) banks trunc hStar hx hComponent hW hStage hJFit hCompFit hLagrange hField hShift
    (leaf_preparation_ancestor_time_le hStage.le) hSize hFit hEnd hCompRoom hStageRoom
  let valid := leafPreparationValidityReg banks
  let one := leafPreparationDecoderBank banks 131
  have hOne : z.regs one = 1 := hzPrepared.ancestors.layout.one
  have hTest : (Cond.eq valid one).Holds z ↔ z.regs valid = 1 := by
    rw [Cond.holds_eq, hOne]
  have hzOccupied : z.regs valid = 1 ↔
      onlineLeafSlot i.divNat ∈ Set.range (u.leafLayout (configuration tower trunc hStar) hj).componentCoord :=
    hzPrepared.occupied_iff tower trunc hStar hj hu i.divNat
  by_cases hv : z.regs valid = 1
  · obtain ⟨⟨κ, p⟩, hp⟩ := hzOccupied.mp hv
    obtain ⟨y, hy, hyFrame, hyValid, hyReady⟩ := hOccupied i x z hzFrame hzComponent hzPrepared hv κ p hp.symm
    have hRun := hz.seq (hy.branch_pos (neg := .op (.copy valid valid)) (hTest.mpr hv))
    exact ⟨y, hRun.mono (by omega), hyFrame, fun _ => hyReady, fun h => (h hyValid).elim⟩
  · have hIdle : ExecBounded (B := Basis.standard) W L (.op (.copy valid valid)) z z 1 := by
      simpa only [Data.set, Function.update_eq_self] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := z) (d := valid) (s := valid))
    have hRun := hz.seq (hIdle.branch_neg (pos := occupied) (hv ∘ hTest.mp))
    exact ⟨z, hRun.mono (by omega), hzFrame, fun he => (hv he).elim, fun _ => hv ∘ hzOccupied.mpr⟩

set_option maxHeartbeats 1200000 in
open Classical in
/-- Install the native probe inputs from the decoded component, exact terminal
summaries and already computed decoding weight. -/
theorem common_leaf_probe_setup_execBounded {n jStar level j W L r base : ℕ}
    (u : TaskAt n (firstTreeStage n) jStar level j) (cfg : Configuration jStar) (h : jStar < j)
    (bank : Fin 64 → Fin r) (native : Fin 18 → Fin r) (component summaryBase summaryCount : Fin r)
    (hNative : native.Injective) (hSep : ∀ i k, native k ≠ bank i)
    (hInputs : ∀ k, native k ≠ component ∧ native k ≠ summaryBase ∧ native k ≠ summaryCount)
    (input : List ℕ) (value : ℕ → Contribution (answerLeafLength n jStar level))
    (query : Bits (targetLength (firstTreeStage n) jStar (level + 1)))
    (κ : u.I) (p : TabulationPair u.Alphabet (cfg.stage j h).labels)
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hx : LeafScalarFrame (W := W) bank .online input value i x)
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
      LeafScalarFrame (W := W) bank .online input value i y ∧
      OnlineLeafOccupied (W := W) (L := L) u cfg h bank native query i y ∧
      y.regs (native 11) = base ∧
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
  refine ⟨y, hy, hyFrame, ?_, hy11, hyMem, hyRegs⟩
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

end DesignPIR.Lib.RTreeTime
