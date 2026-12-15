import DesignPIR.Lib.TreeServers.AncestorScalarSweep
import DesignPIR.Lib.TreeServers.AncestorScalarPreparation

/-! Prepare all genuine selector scalar rows after the leaf component prefix. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit Summaries SummariesAlt Tables TreeBuild TreeMain TwoServers

set_option autoImplicit false

private theorem canonical_ancestor_pair_exists {n J jStar level j : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n J jStar level j}
    (hu : CanonicalTaskAncestry cfg u) (κ : u.I) :
    ∀ i : Fin level, ∃ (v : TaskAt n J jStar i.val (J - i.val * jStar))
      (hj : jStar < J - i.val * jStar)
      (p : TabulationPair v.Alphabet (cfg.stage (J - i.val * jStar) hj).labels),
      (cfg.pairCoord hj v.letterCoord p).val = componentPairDigit J jStar level (u.componentCoord κ).val i := by
  induction hu with
  | root => intro i; exact Fin.elim0 i
  | @child J level j u hj hu ih =>
    intro i
    let component : u.I × TabulationPair u.Alphabet (cfg.stage j hj).labels := κ
    refine Fin.lastCases ?_ (fun k => ?_) i
    · have he := u.stage_eq
      subst j
      exact ⟨u, hj, component.2, (componentPairDigit_used_last u cfg hj component.1 component.2).symm⟩
    · obtain ⟨v, h, p, he⟩ := ih component.1 k
      exact ⟨v, h, p, he.trans (componentPairDigit_used_parent u cfg hj component.1 component.2 k).symm⟩

private theorem canonical_pairs_same_label {n J jStar level j : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (u v : TaskAt n J jStar level j)
    (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (q : TabulationPair v.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hEq : ((configuration tower trunc hStar).pairCoord hj u.letterCoord p).val =
      ((configuration tower trunc hStar).pairCoord hj v.letterCoord q).val) : p.1 = q.1 := by
  let stage := certifiedStage trunc hStar hj
  have hp := (canonicalComponentPair_split u tower trunc hStar hj p).1
  have hq := (canonicalComponentPair_split v tower trunc hStar hj q).1
  rw [hEq] at hp
  have hCode := hp.symm.trans hq
  apply pathCode_injective stage.trace hj stage.trace_nodes
  have hDigits (xs : List Bool) : ∀ d ∈ xs.map Bool.toNat, d < 2 := by
    intro d hd
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
    cases b <;> decide
  have hInj : Function.Injective Bool.toNat := by
    intro a b
    cases a <;> cases b <;> simp
  have hLen := (length_pathCode stage.trace p.1).trans (length_pathCode stage.trace q.1).symm
  apply List.map_injective_iff.mpr hInj
  exact Nat.ofDigits_inj_of_len_eq (by decide : 1 < 2)
    (by simpa only [List.length_map] using hLen) (hDigits _) (hDigits _) hCode

private theorem ancestor_scalar_prefix_frame {r H J jStar count slot span : ℕ}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x y : Data r}
    (hx : LeafPreparedComponent decoder header H J jStar count slot span trunc hStar origin x)
    (hDecoder : ∀ i, y.regs (decoder i) = x.regs (decoder i))
    (hHeader : ∀ i, y.regs (header i) = x.regs (header i))
    (hMem : ∀ a < H + 2 * span, y.mem a = x.mem a)
    (hModRoom : prepComponentModuliBase H J jStar count + stageFieldDegree J < H + 2 * span)
    (hStageRoom : J < span) :
    LeafPreparedComponent decoder header H J jStar count slot span trunc hStar origin y := by
  have h := hx.header
  refine ⟨hx.ancestors.frame_before_moduli hDecoder (fun a ha => hMem a (by omega)),
    ⟨(hHeader 0).trans h.initialStage, (hHeader 2).trans h.degree, (hHeader 3).trans h.scratchBase,
      (hHeader 4).trans h.sliceWidth, (hHeader 5).trans h.componentBase, (hHeader 6).trans h.stageModuliBase⟩,
    ?_⟩
  intro hv
  obtain ⟨h1, hMod, hEntry⟩ := hx.modulus ((hDecoder 94).symm.trans hv)
  refine ⟨(hHeader 1).trans h1, ?_, ?_⟩
  · intro m hPos hLe
    exact (hMem _ (by omega)).trans (hMod m hPos hLe)
  · intro j hj
    exact (hMem _ (by omega)).trans (hEntry j hj)

/-- Exact numerical cutoff-field scalars at the addresses used by the recursive
selector. The pair can be presented through any canonical task at that depth. -/
def CanonicalAncestorScalarRowsAt {n J jStar level : ℕ}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (H span slot : ℕ) (mem : ℕ → ℕ) : Prop :=
  let cfg := configuration tower trunc hStar
  ∀ (i : Fin level) {j : ℕ} (v : TaskAt n J jStar i.val j) (hj : jStar < j)
    (p : TabulationPair v.Alphabet (cfg.stage j hj).labels),
    (cfg.pairCoord hj v.letterCoord p).val = componentPairDigit J jStar (level + 1) slot i.castSucc →
    ∀ ν : Fin (truncationBlocks j jStar),
      mem (H + 2 * span + i.val * truncationBlocks J jStar + ν.val) =
        stageWord jStar (certifiedStageTerminalScalar (certifiedStage trunc hStar hj) p.1 ν)

/-- The prefix selects the component before this code writes the earlier rows. -/
def canonicalAncestorScalarSweepCode {r : ℕ} (keep : Fin r) (decoder : Fin 144 → Fin r)
    (header : Fin 7 → Fin r) (bank : Fin 89 → Fin r) (jStar level : ℕ) : Code Basis.standard r :=
  ancestorScalarSweepCode keep (ancestorScalarStageCode decoder header bank jStar) level

/-- The prefix's existing workspace bound also fits the ancestor scalar rows
and their reused arithmetic space in one slice each. -/
theorem ancestor_scalar_space_of_prefix {W L H J jStar count span : ℕ}
    (hW : 0 < W) (hDegree : stageFieldDegree J < W) (hWidth : lagrangeWidth J ≤ W)
    (hStage : count * jStar < J) (hFit : Fits W L) (hBelow : H + 4 * span ≤ L)
    (hWork : prepComponentWorkspaceEnd H J jStar count ≤ H + span) :
    AncestorScalarSpace W L H J jStar count span := by
  let stride := prepComponentPathStride J jStar
  let countBlocks := truncationBlocks J jStar
  let moduli := prepComponentModuliBase H J jStar count
  have hWork' : moduli + (stageFieldDegree J + 1) + countBlocks +
      terminalMultiplierScratchWords J ≤ H + span := by
    simpa only [moduli, countBlocks, prepComponentWorkspaceEnd, prepComponentScalarBase,
      terminalMultiplierScratchWords, Nat.add_assoc] using hWork
  have hModuli : H + count * stride ≤ moduli := by
    unfold moduli stride prepComponentModuliBase prepComponentCandidateBase prepComponentPathBase
    omega
  have hBlocks : countBlocks ≤ stride := by
    have h : countBlocks ≤ prepComponentPreorderWords J jStar :=
      Nat.le_mul_of_pos_left _ (by omega)
    unfold stride prepComponentPathStride
    omega
  have hRows : (count - 1) * countBlocks ≤ count * stride :=
    Nat.mul_le_mul (Nat.sub_le ..) hBlocks
  have hRowRoom : (count - 1) * countBlocks ≤ span := by omega
  exact ⟨hW, hDegree, hWidth, hStage, hFit, hBelow, by omega, hRowRoom, by omega⟩

/-- A uniform bound for each stage call in the earlier-ancestor sweep. -/
def canonicalAncestorScalarStageTime (J jStar : ℕ) : ℕ :=
  51 + (12019 * (2 ^ jStar) ^ 8) * (2 ^ J) ^ 8

theorem canonical_ancestor_scalar_stage_time_le {J jStar k : ℕ} (hk : (k + 1) * jStar ≤ J) :
    51 + terminalWeightArrayBudget jStar (J - k * jStar - jStar) ≤ canonicalAncestorScalarStageTime J jStar := by
  have hStage : jStar ≤ J - k * jStar := by
    rw [Nat.add_mul, Nat.one_mul] at hk
    omega
  have hBlocks : truncationBlocks (J - k * jStar) jStar ≤ 2 ^ J :=
    Nat.pow_le_pow_right two_pos ((Nat.sub_le ..).trans (Nat.sub_le ..))
  apply Nat.add_le_add_left
  exact (terminalWeightArraySteps_le_blocks (J - k * jStar) jStar hStage).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBlocks 8))

set_option maxHeartbeats 2300000 in
/-- Fill the earlier ancestor rows of the occupied slot and retain the prefix. -/
theorem canonical_ancestor_scalar_sweep_execBounded
    {n J jStar level j H span slot W L r T : ℕ} {origin x : Data r}
    {u : TaskAt n J jStar level j} (tower : Legacy.Statements.lem_tower)
    (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar) (hj : jStar < j)
    (hu : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (hSlot : (u.childComponentCoord (configuration tower trunc hStar) hj (κ, p)).val = slot)
    (decoder : Fin 144 → Fin r) (header : Fin 7 → Fin r) (bank : Fin 89 → Fin r) (keep : Fin r)
    (hBank : bank.Injective)
    (hDecoder : ∀ i k, bank k ≠ decoder i) (hHeader : ∀ i k, bank k ≠ header i)
    (space : AncestorScalarSpace W L H J jStar (level + 1) span)
    (hStageRoom : J < span)
    (hTime : ∀ k < level, 51 + terminalWeightArrayBudget jStar (J - k * jStar - jStar) ≤ T)
    (hx : LeafPreparedComponent decoder header H J jStar (level + 1) slot span trunc hStar origin x)
    (hValid : x.regs (decoder 94) = 1) :
    ∃ y, ExecBounded W L (canonicalAncestorScalarSweepCode keep decoder header bank jStar level)
        x y (1 + level * T) ∧
      CanonicalAncestorScalarRowsAt (n := n) (J := J) (level := level) tower trunc hStar H span slot y.mem ∧
      LeafPreparedComponent decoder header H J jStar (level + 1) slot span trunc hStar origin y ∧
      (∀ addr, OutsideWords (H + 2 * span) (level * truncationBlocks J jStar) addr →
        OutsideWords (H + 3 * span) span addr → y.mem addr = x.mem addr) ∧
      ∀ reg, (∀ k, bank k ≠ reg) → y.regs reg = x.regs reg := by
  let cfg := configuration tower trunc hStar
  choose task hTask pair hPair using canonical_ancestor_pair_exists hu κ
  let stage (i : Fin level) := certifiedStage trunc hStar (hTask i)
  let size (k : ℕ) := truncationBlocks (J - k * jStar) jStar
  let value (k ν : ℕ) : ℕ :=
    if hk : k < level then
      if hν : ν < size k then
        stageWord jStar (certifiedStageTerminalScalar (stage ⟨k, hk⟩) (pair ⟨k, hk⟩).1 ⟨ν, hν⟩)
      else 0
    else 0
  let base := H + 2 * span
  let stride := truncationBlocks J jStar
  let scratch := H + 3 * span
  let untouched (reg : Fin r) := ∀ k, bank k ≠ reg
  have hSize (k : ℕ) : size k ≤ stride :=
    Nat.pow_le_pow_right two_pos (Nat.sub_le_sub_right (Nat.sub_le ..) _)
  have hRows : level * stride ≤ span := by simpa only [Nat.add_sub_cancel] using space.rows
  have hScratch : base + level * stride ≤ scratch := by unfold base scratch; omega
  have hFrame (y : Data r) (hPrefix : ∀ a < base, y.mem a = x.mem a)
      (hRegs : ∀ reg, untouched reg → y.regs reg = x.regs reg) :=
    ancestor_scalar_prefix_frame hx (fun i => hRegs _ (hDecoder i)) (fun i => hRegs _ (hHeader i))
      hPrefix space.geometry hStageRoom
  have hMatch (i : Fin level) :
      (cfg.pairCoord (hTask i) (task i).letterCoord (pair i)).val =
        componentPairDigit J jStar (level + 1) slot i.castSucc := by
    rw [← hSlot, componentPairDigit_used_parent u cfg hj κ p i]
    exact hPair i
  obtain ⟨y, hy, hyRows, hyMem, hyRegs⟩ := ancestor_scalar_sweep_execBounded keep
    (ancestorScalarStageCode decoder header bank jStar) size value untouched x
    (fun k _ => hSize k) hScratch (T := T) (W := W) (L := L) (scratchWords := span)
    (fun k hk a haMem haRegs => by
      let i : Fin level := ⟨k, hk⟩
      have haPrefix := hFrame a haMem haRegs
      have haValid := (haRegs _ (hDecoder 94)).trans hValid
      have haPath := (haPrefix.ancestors.rows i.castSucc i.castSucc.isLt haValid).occupied
        (task i) tower (hTask i) (pair i) (hMatch i)
      let trace := (stage i).trace.label (pair i).1
      obtain ⟨b, hb, hbRow, hbMem, hbRegs⟩ := ancestor_scalar_stage_execBounded
        decoder header bank hBank hDecoder hHeader hStar (by omega : k + 1 < level + 1) space
        haPrefix.ancestors.layout haPrefix.header (stage i).trace_valid.1 (stage i).trace_nodes trace.val
        trace.property (haPrefix.modulus haValid).2.1 haPath.1
      refine ⟨b, hb.mono (hTime k hk), ?_, hbMem, hbRegs⟩
      intro ν hν
      simpa only [base, stride, value, trace, i, dite_eq_left hk, dite_eq_left hν,
        certifiedStageTerminalScalar] using! hbRow ⟨ν, hν⟩)
  have hyPrefix : ∀ a < base, y.mem a = x.mem a :=
    fun a h => hyMem a (Or.inl h) (Or.inl (h.trans_le ((Nat.le_add_right _ _).trans hScratch)))
  refine ⟨y, hy, ?_, hFrame y hyPrefix hyRegs, hyMem, hyRegs⟩
  intro i j' v h q hCoord ν
  have hStage := v.stage_eq
  subst j'
  have hLabel : (pair i).1 = q.1 :=
    canonical_pairs_same_label tower trunc hStar h (task i) v (pair i) q ((hMatch i).trans hCoord.symm)
  have hν : ν.val < size i.val := ν.isLt
  simpa only [base, stride, value, dite_eq_left i.isLt, dite_eq_left hν, hLabel, stage] using
    hyRows i.val i.isLt ν.val hν

end DesignPIR.Lib.TreeServers
