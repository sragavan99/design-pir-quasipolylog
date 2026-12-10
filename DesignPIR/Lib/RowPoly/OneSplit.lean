import DesignPIR.Lib.RowPoly.LayerInterpolation
import DesignPIR.Lib.RowPoly.SplitArithmetic
import DesignPIR.Lib.RowPoly.SplitCounts

/-! One split of an evaluation difference, as in “Interpolation identities from flags”. -/

namespace DesignPIR.Lib.RowPoly

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [Fintype I]

/-- Only detected rows may change, and their forms are retained, perturbed, or replaced. -/
def is_split_child (δ δ' : Difference V I) (μ : Dual V) : Prop :=
  (∀ i ∉ δ.detectedRows, δ'.forms i = δ.forms i) ∧
  ∀ i, δ'.forms i = δ.forms i ∨ δ'.forms i = μ + δ.forms i ∨ δ'.forms i = μ

/-- One interpolation split decreases the count and changes only the detected rows
(`lem:one-split`). -/
lemma exists_bounded_split [FiniteDimensional F2 V]
    (flag : DualFlag V) (δ : Difference V I) {p : ℕ}
    (hp : p < Module.finrank F2 V) (hn : 2 ≤ δ.count)
    (hc : outsideCount flag p δ.forms ≤ splitAllowance δ.count) :
    ∃ μ : Dual V, μ ∈ flag.subspace (p + 1) ∧ ∃ children : List (Difference V I),
      (∀ δ' ∈ children, δ'.count ≤ splitCount δ.count ∧ is_split_child δ δ' μ) ∧
      ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
        δ.apply g = Difference.listSum children g := by
  classical
  obtain ⟨_, hn', _, ha, hwindow⟩ := split_parameters hn
  obtain ⟨v, μ, hμ, hμv, hμw, hv⟩ :=
    exists_split_direction flag δ.forms δ.direction hp (hc.trans_lt ha)
  have hweight : hammingWeight (fun i => δ.forms i v) ≤ splitAllowance δ.count := by
    refine (card_le_card ?_).trans hc
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h => hi (hv _ h)
  let J := ↥δ.detectedRows
  have hcard : Fintype.card J = δ.count := calc
    _ = δ.detectedRows.card := Fintype.card_coe _
    _ = _ := δ.card_detectedRows
  have hwidth : 1 ≤ splitWidth δ.count := by unfold splitWidth; omega
  obtain ⟨points, corrections, hpoints, hcorrections, hinterpolation⟩ :=
    layer_interpolation (I := J) (splitWidth δ.count)
      (splitWidth δ.count + splitAllowance δ.count) hwidth (by rw [hcard]; omega)
  let lift (T : Finset J) : Finset I := T.image Subtype.val
  have hlift (T : Finset J) : lift T ⊆ δ.detectedRows := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact j.property
  have hliftCard (T : Finset J) : (lift T).card = T.card :=
    card_image_of_injective T Subtype.val_injective
  let replace (T : Finset J) : Difference V I :=
    ⟨δ.x, δ.y, (lift T).piecewise (fun _ => μ) δ.forms⟩
  let toggle (T : Finset J) : I → Dual V :=
    (lift T).piecewise (fun i => μ + δ.forms i) δ.forms
  let left (T : Finset J) : Difference V I := ⟨δ.x, δ.x + v, toggle T⟩
  let right (T : Finset J) : Difference V I := ⟨δ.x + v, δ.y, toggle T⟩
  have hreplace (T : Finset J) : is_split_child δ (replace T) μ := by
    constructor
    · intro i hi
      exact piecewise_eq_of_notMem (lift T) (fun _ => μ) δ.forms (fun h => hi (hlift T h))
    · intro i
      by_cases hi : i ∈ lift T
      · exact Or.inr (Or.inr (piecewise_eq_of_mem (lift T) (fun _ => μ) δ.forms hi))
      · exact Or.inl (piecewise_eq_of_notMem (lift T) (fun _ => μ) δ.forms hi)
  have htoggle (T : Finset J) (δ' : Difference V I) (heq : δ'.forms = toggle T) :
      is_split_child δ δ' μ := by
    unfold is_split_child
    rw [heq]
    constructor
    · intro i hi
      exact piecewise_eq_of_notMem _ _ _ (fun h => hi (hlift T h))
    · intro i
      by_cases hi : i ∈ lift T
      · exact Or.inr (Or.inl (piecewise_eq_of_mem _ _ _ hi))
      · exact Or.inl (piecewise_eq_of_notMem _ _ _ hi)
  refine ⟨μ, hμ, corrections.map replace ++ points.flatMap (fun T => [left T, right T]), ?_, ?_⟩
  · intro δ' hδ'
    rcases List.mem_append.mp hδ' with hmem | hmem
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hmem
      refine ⟨?_, hreplace T⟩
      have hTcard := hcorrections T hT
      change (Difference.mk δ.x δ.y ((lift T).piecewise (fun _ => μ) δ.forms)).count ≤ _
      rw [split_replacement_count δ μ (lift T) (hlift T) hμw, hliftCard]
      unfold splitWidth at hTcard
      omega
    · obtain ⟨T, hT, hmem⟩ := List.mem_flatMap.mp hmem
      have ⟨hlow, hupp⟩ := hpoints T hT
      rcases List.mem_cons.mp hmem with rfl | hmem
      · refine ⟨(split_left_count δ μ (lift T) v).trans ?_, htoggle T _ rfl⟩
        rw [hliftCard]
        omega
      · obtain rfl := List.mem_singleton.mp hmem
        refine ⟨(split_right_count δ μ (lift T) v (hlift T) hμw hμv).trans ?_, htoggle T _ rfl⟩
        rw [hliftCard]
        unfold splitWidth at hlow
        omega
  · intro X _ _ g
    have hsum (T : Finset J) (x : V) :
        g x (toggle T) = ∑ S ∈ T.powerset, g x (replace S).forms := by
      have h := (g x).map_piecewise_add (fun _ => μ) δ.forms (lift T)
      change g x (toggle T) = _ at h
      rw [show lift T = T.image Subtype.val by rfl, powerset_image, sum_image] at h
      · exact h
      · exact image_injOn_powerset_of_injOn Subtype.val_injective.injOn
    have hlayer (T : Finset J) :
        (left T).apply g + (right T).apply g = ∑ S ∈ T.powerset, (replace S).apply g := by
      change (g δ.x (toggle T) + g (δ.x + v) (toggle T)) +
        (g (δ.x + v) (toggle T) + g δ.y (toggle T)) =
        ∑ S ∈ T.powerset, (g δ.x (replace S).forms + g δ.y (replace S).forms)
      rw [add_assoc (g δ.x (toggle T)), ← add_assoc (g (δ.x + v) (toggle T)),
        add_self_eq_zero_of_module, zero_add,
        hsum T δ.x, hsum T δ.y, Finset.sum_add_distrib]
    have h := hinterpolation X (fun S => (replace S).apply g)
    have hbase : replace ∅ = δ := by
      apply congrArg (Difference.mk δ.x δ.y)
      funext i
      exact piecewise_eq_of_notMem (lift ∅) (fun _ => μ) δ.forms (by simp [lift])
    rw [hbase] at h
    rw [Difference.listSum, List.map_append, List.sum_append, List.map_map, sum_list_flatMap,
      add_comm]
    simpa only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, hlayer] using h

end DesignPIR.Lib.RowPoly
