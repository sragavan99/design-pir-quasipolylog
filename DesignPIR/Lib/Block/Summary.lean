import DesignPIR.Statements.BlockSummary
import DesignPIR.Lib.Legacy.Statements.BlockSummary

/-! Linear summaries of the terminal entries, indexed by a supplied slot layout. -/

namespace DesignPIR.Lib.Block

open Finset

/-- The number of table coordinates multiplied by the field degree fits the padded layout. -/
noncomputable def entryLayout {Alphabet : Type} [Fintype Alphabet] (jStar : ℕ)
    (hcard : (lagrangeQueryDictionary jStar).card ≤
      (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar)
    (hq : 1 ≤ Fintype.card Alphabet) : BlockSummaryLayout Alphabet jStar := by
  classical
  let U := lagrangeQueryDictionary jStar
  refine (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb ?_)
  rw [Fintype.card_prod, Fintype.card_fin]
  have hslots : Fintype.card (TableCoordinate Alphabet U) ≤
      (lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar * Fintype.card Alphabet ^ lagrangeQueryCap jStar := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_coe]
    calc
      _ ≤ ∑ _ : U, Fintype.card Alphabet ^ lagrangeQueryCap jStar := by
        refine sum_le_sum fun u _ => Nat.pow_le_pow_right hq ?_
        simpa [U, lagrangeQueryDictionary, cappedDictionary] using u.property
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard
  unfold summaryLength
  calc
    _ ≤ ((lagrangeWidth jStar + 1) ^ lagrangeQueryCap jStar *
        Fintype.card Alphabet ^ lagrangeQueryCap jStar) * stageFieldDegree jStar :=
      Nat.mul_le_mul_right _ hslots
    _ = _ := by ac_rfl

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
    (h : data.Valid (stageProjection j)) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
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
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (i : Fin (stageFieldDegree jStar)) :
    TableFamily Alphabet (lagrangeQueryDictionary j) →ₗ[F2] F2 := by
  classical
  let u : Finset (Fin (lagrangeWidth jStar)) := c.1.val
  let φ := (Function.Embedding.subtype fun r => r ∈ u).trans ((labels.path p.1).terminalEmbedding ν)
  exact if hc : wordConsistent φ p.2 c.2 then
    let z := (exists_extend_word φ hc).choose
    (stageFieldBasis jStar).coord i ∘ₗ LinearMap.proj u ∘ₗ data.entryMap p.1 ν ∘ₗ readEntriesLinear z
  else 0

private theorem slotLinear_apply {Alphabet : Type} [Nonempty Alphabet] {j jStar : ℕ}
    {labels : TruncationLabels j jStar} {data : TruncationData labels} (h : data.Valid (stageProjection j))
    (p : TabulationPair Alphabet labels) (ν : Fin (truncationBlocks j jStar))
    (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar)) (i : Fin (stageFieldDegree jStar))
    (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) (z : Fin (lagrangeWidth j) → Alphabet)
    (hz : (fun r : (labels.path p.1).sharedPositions => z r) = p.2)
    (hc : (fun r : (c.1 : Finset (Fin (lagrangeWidth jStar))) =>
      z ((labels.path p.1).terminalEmbedding ν r)) = c.2) :
    slotLinear data p ν c i Y = (stageFieldBasis jStar).coord i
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
  apply congrArg ((stageFieldBasis jStar).coord i)
  apply entryMap_eq_of_agree h
  · intro r
    exact (congrFun hz'.1 r).trans (congrFun hz r).symm
  · intro r
    exact (congrFun hz'.2 r).trans (congrFun hc r).symm

/-- The summaries associated to a slot layout record the terminal entries for each consistent
partial word and use zero on all other slots. -/
noncomputable def summaryFamily {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (layout : BlockSummaryLayout Alphabet jStar) : BlockSummaryFamily Alphabet labels := by
  classical
  exact fun p ν =>
    { summarize := LinearMap.pi fun i => if hi : i ∈ Set.range layout then
        slotLinear data p ν hi.choose.1 hi.choose.2
      else 0
      evaluate := fun h σ => if wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ then
        data.functional p.1 ν ((lagrangeTower jStar).evalAnswerCoefficient
          ((labels.path p.1).terminalAnswerSet ν) (layout.entries h σ))
      else 0 }

private theorem summaryFamily_summarize_slot {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} (data : TruncationData labels)
    (layout : BlockSummaryLayout Alphabet jStar) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar))
    (i : Fin (stageFieldDegree jStar)) (Y : TableFamily Alphabet (lagrangeQueryDictionary j)) :
    (summaryFamily data layout p ν).summarize Y (layout (c, i)) = slotLinear data p ν c i Y := by
  classical
  have hs : layout (c, i) ∈ Set.range layout := Set.mem_range_self _
  simp only [summaryFamily, LinearMap.pi_apply, dite_eq_left hs]
  rw [show hs.choose = (c, i) from layout.injective hs.choose_spec]

/-- Every slot layout yields summaries with the prescribed entry-layout specification. -/
theorem summaryFamily_hasEntryLayout {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {j jStar : ℕ} {labels : TruncationLabels j jStar} {data : TruncationData labels}
    (h : data.Valid (stageProjection j)) (layout : BlockSummaryLayout Alphabet jStar) :
    (summaryFamily data layout).HasEntryLayout data := by
  classical
  refine ⟨layout, fun p ν => ⟨?_, ?_, ?_, fun _ _ => rfl⟩⟩
  · intro c i Y z hz hc
    rw [summaryFamily_summarize_slot, slotLinear_apply h p ν c i Y z hz hc]
  · intro c i Y hc
    rw [summaryFamily_summarize_slot]
    let φ := (Function.Embedding.subtype fun r => r ∈ c.1.val).trans
      ((labels.path p.1).terminalEmbedding ν)
    have hc' : ¬ wordConsistent φ p.2 c.2 := hc
    rw [slotLinear, dite_eq_right hc']
    rfl
  · intro Y i hi
    simp only [summaryFamily, LinearMap.pi_apply, dite_eq_right hi, LinearMap.zero_apply]

end DesignPIR.Lib.Block
