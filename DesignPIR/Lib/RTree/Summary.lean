import DesignPIR.Statements.BlockSummary
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Block.Degree
import DesignPIR.Lib.Block.Summary

/-! Linear summaries of the terminal entries, indexed by a supplied slot layout. -/

namespace DesignPIR.Lib.RTree

open Finset

private theorem exists_extend_word {Alphabet X R : Type} [Nonempty Alphabet]
    {shared : Finset X} (φ : R ↪ X) {γ : shared → Alphabet} {σ : R → Alphabet}
    (h : wordConsistent φ γ σ) :
    ∃ z : X → Alphabet, (fun r : shared => z r) = γ ∧ z ∘ φ = σ := by
  classical
  let z (x : X) : Alphabet :=
    if hx : x ∈ shared then γ ⟨x, hx⟩
    else if hr : ∃ r, φ r = x then σ hr.choose else Classical.arbitrary Alphabet
  refine ⟨z, funext fun r => by simp [z, r.property], funext fun r => ?_⟩
  by_cases hr : φ r ∈ shared
  · simpa only [Function.comp, z, dite_eq_left hr] using (h r hr).symm
  · have hex : ∃ r', φ r' = φ r := ⟨r, rfl⟩
    simp only [Function.comp, z, dite_eq_right hr, dite_eq_left hex]
    rw [φ.injective hex.choose_spec]

private noncomputable def readEntriesLinear {Alphabet : Type} {j : ℕ}
    (z : Fin (lagrangeWidth j) → Alphabet) :
    TableFamily Alphabet (lagrangeQueryDictionary j) →ₗ[F2] StageEntries j :=
  LinearMap.pi fun u => if hu : u ∈ lagrangeQueryDictionary j then
    (Algebra.linearMap F2 (StageField j)).comp (LinearMap.proj ⟨⟨u, hu⟩, fun r => z r⟩)
  else 0

private theorem readEntriesLinear_apply {Alphabet : Type} {j : ℕ}
    (z : Fin (lagrangeWidth j) → Alphabet) (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    readEntriesLinear z Y = EntryVector.ofBinary (tableRead Y z) := by
  funext u
  by_cases hu : u ∈ lagrangeQueryDictionary j <;>
    simp [readEntriesLinear, EntryVector.ofBinary, tableRead, hu]

private theorem entryMap_eq_of_agree {Alphabet : Type} {j jStar : ℕ}
    {labels : TruncationLabels j jStar} {data : TruncationData labels}
    {choices : LagrangeFieldChoices} (h : data.ValidWith choices (choices.stageProjection j)) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar))) (Y : TableFamily Alphabet (lagrangeQueryDictionary j))
    (z z' : Fin (lagrangeWidth j) → Alphabet)
    (hs : ∀ r : (labels.path η).sharedPositions, z r = z' r)
    (hu : ∀ r : u, z ((labels.path η).terminalEmbedding ν r) = z' ((labels.path η).terminalEmbedding ν r)) :
    data.entryMap η ν (EntryVector.ofBinary (tableRead Y z)) u =
      data.entryMap η ν (EntryVector.ofBinary (tableRead Y z')) u := by
  refine h.coordinate_support η ν u _ _ fun v hv => ?_
  obtain ⟨s, hs', rfl⟩ := mem_image.mp hv
  let φ := (labels.path η).terminalEmbedding ν
  have he : (fun r : (u.image φ ∪ s : Finset (Fin (lagrangeWidth j))) => z r) =
      (fun r : (u.image φ ∪ s : Finset (Fin (lagrangeWidth j))) => z' r) := by
    funext r
    rcases mem_union.mp r.property with hr | hr
    · obtain ⟨q, hq, he⟩ := mem_image.mp hr
      have hq' : z (φ q) = z' (φ q) := hu ⟨q, hq⟩
      rw [he] at hq'
      exact hq'
    · exact hs ⟨r, mem_powerset.mp hs' hr⟩
  simp only [EntryVector.ofBinary, tableRead]
  split
  · rw [he]
  · rfl

private noncomputable def slotLinear {Alphabet : Type} [Nonempty Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (i : Fin (stageFieldDegree jStar)) :
    TableFamily Alphabet (lagrangeQueryDictionary j) →ₗ[F2] F2 := by
  classical
  let u : Finset (Fin (lagrangeWidth jStar)) := c.1.val
  let φ := (Function.Embedding.subtype fun r => r ∈ u).trans ((labels.path p.1).terminalEmbedding ν)
  exact if hc : wordConsistent φ p.2 c.2 then
    let z := (exists_extend_word φ hc).choose
    basis.coord i ∘ₗ LinearMap.proj u ∘ₗ data.entryMap p.1 ν ∘ₗ readEntriesLinear z
  else 0

private theorem slotLinear_apply {Alphabet : Type} [Nonempty Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} {data : TruncationData labels} {choices : LagrangeFieldChoices} (h : data.ValidWith choices (choices.stageProjection j))
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (i : Fin (stageFieldDegree jStar))
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (z : Fin (lagrangeWidth j) → Alphabet)
    (hz : (fun r : (labels.path p.1).sharedPositions => z r) = p.2)
    (hc : (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) =>
      z ((labels.path p.1).terminalEmbedding ν r)) = c.2) :
    slotLinear data basis p ν c i Y = basis.coord i
      (data.entryMap p.1 ν (EntryVector.ofBinary (tableRead Y z)) c.1) := by
  classical
  let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
    ((labels.path p.1).terminalEmbedding ν)
  have hc' : wordConsistent φ p.2 c.2 := by
    intro r hr
    rw [← hc, ← hz]
    rfl
  unfold slotLinear
  rw [dite_eq_left hc']
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, readEntriesLinear_apply]
  let z' := (exists_extend_word φ hc').choose
  have hz' := (exists_extend_word φ hc').choose_spec
  apply congrArg (basis.coord i)
  apply entryMap_eq_of_agree h
  · intro r
    exact (congrFun hz'.1 r).trans (congrFun hz r).symm
  · intro r
    exact (congrFun hz'.2 r).trans (congrFun hc r).symm

/-- The summaries associated to a slot layout record the terminal entries for each consistent
partial word and use zero on all other slots. -/
noncomputable def summaryFamily {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (choices : LagrangeFieldChoices)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (layout : BlockSummaryLayout Alphabet jStar) : BlockSummaryFamily Alphabet labels := by
  classical
  exact fun p ν =>
    { summarize := LinearMap.pi fun i => if hi : i ∈ Set.range layout then
        slotLinear data basis p ν hi.choose.1 hi.choose.2
      else 0
      evaluate := fun h σ => if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTowerWith choices jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entriesIn basis h σ))
      else 0 }

private theorem summaryFamily_summarize_slot {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (choices : LagrangeFieldChoices)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (layout : BlockSummaryLayout Alphabet jStar) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (i : Fin (stageFieldDegree jStar)) (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    (summaryFamily data choices basis layout p ν).summarize Y (layout (c, i)) = slotLinear data basis p ν c i Y := by
  classical
  have hs : layout (c, i) ∈ Set.range layout := Set.mem_range_self _
  simp only [summaryFamily, LinearMap.pi_apply, dite_eq_left hs]
  rw [show hs.choose = (c, i) from layout.injective hs.choose_spec]

/-- Every slot layout yields summaries with the prescribed entry-layout specification. -/
theorem summaryFamily_hasEntryLayout {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} {data : TruncationData labels}
    {choices : LagrangeFieldChoices} (h : data.ValidWith choices (choices.stageProjection j))
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (layout : BlockSummaryLayout Alphabet jStar) :
    (summaryFamily data choices basis layout).HasEntryLayoutIn choices basis data := by
  classical
  refine ⟨layout, fun p ν => ⟨?_, ?_, ?_, fun _ _ => rfl⟩⟩
  · intro c i Y z hz hc
    rw [summaryFamily_summarize_slot, slotLinear_apply h basis p ν c i Y z hz hc]
  · intro c i Y hc
    rw [summaryFamily_summarize_slot]
    let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
      ((labels.path p.1).terminalEmbedding ν)
    have hc' : ¬ wordConsistent φ p.2 c.2 := hc
    rw [slotLinear, dite_eq_right hc']
    rfl
  · intro Y i hi
    simp only [summaryFamily, LinearMap.pi_apply, dite_eq_right hi, LinearMap.zero_apply]

/-- Clauses (1) and (2) of `BlockSummary.Valid` follow from `HasEntryLayoutIn`, for every data
and every layout, given only that the query sets of `H_{jStar}` lie in its capped dictionary. -/
theorem valid_agreement_and_inconsistency {j jStar : ℕ} {Alphabet : Type} [Fintype Alphabet]
    [DecidableEq Alphabet]
    {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (choices : LagrangeFieldChoices)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (hcap : (lagrangeTowerWith choices jStar).querySets ⊆ lagrangeQueryDictionary jStar)
    (S : BlockSummaryFamily Alphabet labels) (hS : S.HasEntryLayoutIn choices basis data)
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar)) :
    (∀ Y z, (fun r : (labels.path p.1).sharedPositions => z r) = p.2 →
        data.functional p.1 ν ((lagrangeTowerWith choices jStar).evalAnswerCoefficient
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
  simp only [BlockSummaryLayout.entriesIn, dite_eq_left hu', BlockSummaryLayout.readIn]
  set v := (data.entryMap p.1 ν) (EntryVector.ofBinary (tableRead Y z)) u with hv
  have hcoord : (fun i => (S p ν).summarize Y (layout (⟨⟨u, hu'⟩, fun r => (z ∘
      ⇑((labels.path p.1).terminalEmbedding ν)) r⟩, i))) = basis.equivFun v := by
    funext i
    rw [ha _ i Y z hz rfl]
    simp [Module.Basis.equivFun_apply, Module.Basis.coord_apply, hv]
  rw [hcoord, LinearEquiv.symm_apply_apply]

private noncomputable def layoutEntryLinear {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) :
    Bits (summaryLength jStar (Fintype.card Alphabet)) →ₗ[F2] StageField jStar :=
  if hu : u ∈ lagrangeQueryDictionary jStar then
    basis.equivFun.symm.toLinearMap ∘ₗ
      LinearMap.pi (fun i => LinearMap.proj (layout (⟨⟨u, hu⟩, fun r => σ r⟩, i)))
  else 0

private theorem layoutEntryLinear_apply {Alphabet : Type} [Fintype Alphabet] {jStar : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (u : Finset (Fin (lagrangeWidth jStar))) (h : Bits (summaryLength jStar (Fintype.card Alphabet))) :
    layoutEntryLinear layout basis σ u h = layout.entriesIn basis h σ u := by
  by_cases hu : u ∈ lagrangeQueryDictionary jStar
  · simp [layoutEntryLinear, BlockSummaryLayout.entriesIn, BlockSummaryLayout.readIn, hu]
  · simp [layoutEntryLinear, BlockSummaryLayout.entriesIn, hu]

/-- The entry-layout equations imply validity for every summary family with those equations. -/
theorem valid_of_hasEntryLayoutIn {Alphabet : Type} [Fintype Alphabet] [DecidableEq Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (choices : LagrangeFieldChoices)
    (basis : Module.Basis (Fin (stageFieldDegree jStar)) F2 (StageField jStar))
    (hcap : (lagrangeTowerWith choices jStar).querySets ⊆ lagrangeQueryDictionary jStar)
    (hdeg : (lagrangeTowerWith choices jStar).HasTableDegree (2 ^ jStar))
    (summaries : BlockSummaryFamily Alphabet labels) (hs : summaries.HasEntryLayoutIn choices basis data) :
    summaries.ValidWith choices data := by
  classical
  intro p ν
  obtain ⟨h₁, h₂⟩ := valid_agreement_and_inconsistency data choices basis hcap summaries hs p ν
  refine ⟨h₁, h₂, fun σ => ?_⟩
  obtain ⟨layout, hl⟩ := hs
  obtain ⟨_, _, _, hEval⟩ := hl p ν
  by_cases hc : wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ
  · let L (u : Finset (Fin (lagrangeWidth jStar))) :=
      (layoutEntryLinear layout basis σ u).comp (summaries p ν).summarize
    have he : (fun Y => (summaries p ν).evaluate ((summaries p ν).summarize Y) σ) =
        fun Y => data.functional p.1 ν ((lagrangeTowerWith choices jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (fun u => L u Y)) := by
      funext Y
      simp only [hEval, ite_eq_left hc, L, LinearMap.comp_apply, layoutEntryLinear_apply]
    rw [he]
    exact Block.cubeDeg_evalAnswerCoefficient_le _ hdeg _ L _
  · have he : (fun Y => (summaries p ν).evaluate ((summaries p ν).summarize Y) σ) = fun _ => 0 :=
      funext fun Y => h₂ ((summaries p ν).summarize Y) σ hc
    rw [he]
    simp [cubeDeg, cubeCoeff]


/-- Obtain the summary layout and certify every family using that layout specification. -/
theorem block_summary (hTower : Statements.lem_tower) (hCount : Statements.cor_lagrange_tower) :
    Statements.lem_block_summary := by
  intro choices j jStar _ _ Alphabet _ _ hq basis labels data hd
  have hcap : (lagrangeTowerWith choices jStar).querySets ⊆ lagrangeQueryDictionary jStar := by
    intro u hu
    simpa [lagrangeQueryDictionary, cappedDictionary] using (hTower choices jStar).2.1 u hu
  have hdeg : (lagrangeTowerWith choices jStar).HasTableDegree (2 ^ jStar) :=
    fun m hm => ((hTower choices jStar).2.2.2.1 m hm).1.le
  have valid := valid_of_hasEntryLayoutIn (Alphabet := Alphabet) data choices basis hcap hdeg
  have : Nonempty Alphabet := Fintype.card_pos_iff.mp (by omega)
  let layout : BlockSummaryLayout Alphabet jStar :=
    Block.entryLayout jStar (hCount.1 _ _) (by omega)
  let S := summaryFamily data choices basis layout
  have hS : S.HasEntryLayoutIn choices basis data := summaryFamily_hasEntryLayout hd basis layout
  exact ⟨⟨S, valid S hS, hS⟩, valid⟩

end DesignPIR.Lib.RTree
