import DesignPIR.Statements.BlockSummary
import DesignPIR.Lib.Legacy.Statements.BlockSummary
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower

/-! Given `lem:tower`, the second part of `lem:block-summary` follows from its first part: every
summary family with an entry layout is valid. -/

namespace DesignPIR.Lib.EveryChoice

open DesignPIR DesignPIR.Statements Finset

/-- Clauses (1) and (2) of `BlockSummary.Valid` follow from `HasEntryLayout`, for every data
and every layout, given only that the query sets of `H_{jStar}` lie in its capped dictionary
(`Legacy.Statements.lem_tower`'s query cap). `data.Valid` is not used. -/
theorem block_part2_clauses12 {j jStar : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet]
    {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (hcap : (lagrangeTower jStar).querySets ⊆ lagrangeQueryDictionary jStar)
    (S : BlockSummaryFamily Alphabet labels) (hS : S.HasEntryLayout data)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar)) :
    (∀ Y z, (fun r : (labels.path p.1).sharedPositions => z r) = p.2 →
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν)
          (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)))) =
        (S p ν).evaluate ((S p ν).summarize Y) (z ∘ (labels.path p.1).terminalEmbedding ν)) ∧
    (∀ h σ, ¬ wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ →
        (S p ν).evaluate h σ = 0) := by
  obtain ⟨layout, hL⟩ := hS
  obtain ⟨ha, -, -, hd⟩ := hL p ν
  refine ⟨fun Y z hz => ?_, fun h σ hσ => by rw [hd]; simp [hσ]⟩
  have hcons : wordConsistent (⇑((labels.path p.1).terminalEmbedding ν)) p.2
      (z ∘ ⇑((labels.path p.1).terminalEmbedding ν)) := by
    intro r hr
    rw [← hz]
    rfl
  rw [hd]; simp only [hcons, ite_true]
  congr 1
  unfold MLPoly.evalAnswerCoefficient
  refine Finset.sum_congr rfl fun m hm => Finset.prod_congr rfl fun u hu => ?_
  have hu' : u ∈ lagrangeQueryDictionary jStar :=
    hcap (Finset.mem_biUnion.mpr ⟨m, (Finset.mem_filter.mp hm).1, hu⟩)
  simp only [BlockSummaryLayout.entries, dite_eq_left hu', BlockSummaryLayout.read]
  set v := (data.entryMap p.1 ν) (EntryVector.ofBinary (tableRead Y z)) u with hv
  have hcoord : (fun i => (S p ν).summarize Y (layout (⟨⟨u, hu'⟩, fun r => (z ∘
      ⇑((labels.path p.1).terminalEmbedding ν)) r⟩, i))) = (stageFieldBasis jStar).equivFun v := by
    funext i
    rw [ha _ i Y z hz rfl]
    simp [Module.Basis.equivFun_apply, Module.Basis.coord_apply, hv]
  rw [hcoord, LinearEquiv.symm_apply_apply]

/-- Every family with an entry layout is valid, given any valid family (the first part's
witness) and the query cap of `H_{jStar}`: clause (3) transfers because, at a consistent
block word, both evaluations equal the factor at one fixed record. -/
theorem block_part2_of_witness {j jStar : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet] [Nonempty Alphabet]
    {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (hcap : (lagrangeTower jStar).querySets ⊆ lagrangeQueryDictionary jStar)
    (S₀ : BlockSummaryFamily Alphabet labels) (h₀ : S₀.Valid data)
    (S : BlockSummaryFamily Alphabet labels) (hS : S.HasEntryLayout data) :
    S.Valid data := by
  intro p ν
  obtain ⟨h1, h2⟩ := block_part2_clauses12 data hcap S hS p ν
  obtain ⟨g1, -, g3⟩ := h₀ p ν
  refine ⟨fun Y z hz => h1 Y z hz, h2, ?_⟩
  · intro σ
    classical
    let φ := (labels.path p.1).terminalEmbedding ν
    by_cases hc : wordConsistent φ p.2 σ
    · -- a record that agrees with the shared word and has block word `σ`
      let z : Fin (lagrangeWidth j) → Alphabet := fun x =>
        if hx : x ∈ (labels.path p.1).sharedPositions then p.2 ⟨x, hx⟩
        else if h : ∃ r, φ r = x then σ h.choose else Classical.arbitrary Alphabet
      have hz : (fun r : (labels.path p.1).sharedPositions => z r) = p.2 := by
        funext r
        simp [z, r.2]
      have hzσ : z ∘ φ = σ := by
        funext r
        by_cases hr : φ r ∈ (labels.path p.1).sharedPositions
        · simp only [Function.comp, z, dite_eq_left hr]
          exact (hc r hr).symm
        · have hex : ∃ r', φ r' = φ r := ⟨r, rfl⟩
          simp only [Function.comp, z, dite_eq_right hr, dite_eq_left hex]
          rw [φ.injective hex.choose_spec]
      have hfun : (fun Y => (S p ν).evaluate ((S p ν).summarize Y) σ) =
          fun Y => (S₀ p ν).evaluate ((S₀ p ν).summarize Y) σ := by
        funext Y
        rw [← hzσ]
        exact (h1 Y z hz).symm.trans (g1 Y z hz)
      rw [hfun]
      exact g3 σ
    · have hzero : (fun Y => (S p ν).evaluate ((S p ν).summarize Y) σ) = fun _ => 0 :=
        funext fun Y => h2 _ σ hc
      rw [hzero]
      simp [cubeDeg, cubeCoeff]

/-- Hence `Legacy.Statements.lem_block_summary` is equivalent to its first conjunct, given `Legacy.Statements.lem_tower`. -/
theorem lem_block_summary_of_part1 (htower : Legacy.Statements.lem_tower)
    (part1 : ∀ (j jStar : ℕ), 1 ≤ jStar → jStar < j →
      ∀ (Alphabet : Type) [Fintype Alphabet] [DecidableEq Alphabet], 2 ≤ Fintype.card Alphabet →
      ∀ (labels : TruncationLabels j jStar) (data : TruncationData labels),
        data.Valid (stageProjection j) →
        ∃ S : BlockSummaryFamily Alphabet labels, S.Valid data ∧ S.HasEntryLayout data) :
    Legacy.Statements.lem_block_summary := by
  intro j jStar h1 h2 Alphabet _ _ hq labels data hd
  refine ⟨part1 j jStar h1 h2 Alphabet hq labels data hd, fun S hS => ?_⟩
  obtain ⟨S₀, hS₀, -⟩ := part1 j jStar h1 h2 Alphabet hq labels data hd
  have : Nonempty Alphabet := Fintype.card_pos_iff.mp (by omega)
  have hcap : (lagrangeTower jStar).querySets ⊆ lagrangeQueryDictionary jStar := by
    intro u hu
    have := (htower jStar).2.1 u hu
    simp [lagrangeQueryDictionary, cappedDictionary, this]
  exact block_part2_of_witness data hcap S₀ hS₀ S hS

end DesignPIR.Lib.EveryChoice
