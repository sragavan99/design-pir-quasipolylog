import DesignPIR.Lib.RowPoly.OneSplit
import DesignPIR.Lib.RowPoly.SplitArithmetic

/-! The chain invariant, profile estimate, and termination of the split tree in “Interpolation identities from flags”. -/

namespace DesignPIR.Lib.RowPoly

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]

private theorem splitReserve_nonneg : 0 ≤ splitReserve := by
  unfold splitReserve
  positivity

private noncomputable def reservedProfile (flag : DualFlag V) (δ : Difference V I) (j : ℕ) : ℝ :=
  ((outsideCount flag j δ.forms : ℝ) + splitReserve * ((δ.count - 1 : ℕ) : ℝ)) *
    (Real.sqrt 2) ^ j

/-- The first unchanged-profile level is zero at the root and one more than the preceding
split level elsewhere. Below it, the reserve pays for subsequent changes. -/
private structure SplitState (flag : DualFlag V) (ρ : I → Dual V) (L : ℝ)
    (δ : Difference V I) (q : ℕ) : Prop where
  count_le : (δ.count : ℝ) ≤ L
  aligned : ∀ i, δ.forms i ∈ flag.subspace q ∨ δ.forms i - ρ i ∈ flag.subspace q
  reserve_le : ∀ j < q, reservedProfile flag δ j ≤ 166 * L
  level_ge : ∀ p, is_split_level L δ.count p → q ≤ p

private theorem SplitState.outsideCount_le {flag : DualFlag V} {ρ : I → Dual V} {L : ℝ}
    {δ : Difference V I} {q j : ℕ} (hδ : SplitState flag ρ L δ q) (hj : q ≤ j) :
    outsideCount flag j δ.forms ≤ outsideCount flag j ρ := by
  classical
  unfold outsideCount
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  intro hρi
  rcases hδ.aligned i with hiq | hiq
  · exact hi (flag.monotone_subspace hj hiq)
  · have hd := flag.monotone_subspace hj hiq
    exact hi (by simpa only [sub_add_cancel] using (flag.subspace j).add_mem hd hρi)

private theorem outsideCount_child_le (flag : DualFlag V) (j : ℕ) {δ δ' : Difference V I}
    (hsame : ∀ i ∉ δ.detectedRows, δ'.forms i = δ.forms i) :
    outsideCount flag j δ'.forms ≤ outsideCount flag j δ.forms + δ.count := by
  classical
  let outside (d : Difference V I) := univ.filter fun i => d.forms i ∉ flag.subspace j
  have hsub : outside δ' ⊆ outside δ ∪ δ.detectedRows := by
    intro i hi
    by_cases hdet : i ∈ δ.detectedRows
    · exact mem_union_right _ hdet
    · apply mem_union_left
      simpa only [outside, mem_filter, mem_univ, true_and, hsame i hdet] using hi
  exact (card_le_card hsub).trans (card_union_le _ _)

private theorem SplitState.child {flag : DualFlag V} {ρ : I → Dual V} {L : ℝ}
    {δ δ' : Difference V I} {q p : ℕ} {μ : Dual V}
    (hδ : SplitState flag ρ L δ q) (hρ : has_profile_bound flag ρ L) (hn : 2 ≤ δ.count)
    (hp₀ : 1 ≤ p) (hp : is_split_level L δ.count p) (hμ : μ ∈ flag.subspace (p + 1))
    (hcount : δ'.count ≤ splitCount δ.count)
    (hsame : ∀ i ∉ δ.detectedRows, δ'.forms i = δ.forms i)
    (hform : ∀ i, δ'.forms i = δ.forms i ∨ δ'.forms i = μ + δ.forms i ∨ δ'.forms i = μ) :
    SplitState flag ρ L δ' (p + 1) := by
  obtain ⟨_, hlt, hdec, _, _⟩ := split_parameters hn
  have hcount_le : (δ'.count : ℝ) ≤ δ.count := by exact_mod_cast hcount.trans hlt.le
  have hdec' : ((δ'.count - 1 : ℕ) : ℝ) * Real.sqrt 2 ≤ ((δ.count - 1 : ℕ) : ℝ) := by
    refine (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg 2)).trans hdec
    exact_mod_cast Nat.sub_le_sub_right hcount 1
  refine ⟨hcount_le.trans hδ.count_le, ?_, ?_, ?_⟩
  · intro i
    have hqp : q ≤ p + 1 := (hδ.level_ge p hp).trans (Nat.le_succ p)
    have hmove : δ.forms i ∈ flag.subspace (p + 1) ∨ δ.forms i - ρ i ∈ flag.subspace (p + 1) :=
      (hδ.aligned i).imp (fun h => flag.monotone_subspace hqp h)
        (fun h => flag.monotone_subspace hqp h)
    rcases hform i with h | h | h
    · rwa [h]
    · rw [h]
      rcases hmove with hslot | hslot
      · exact Or.inl ((flag.subspace _).add_mem hμ hslot)
      · exact Or.inr (by
          rw [add_sub_assoc]
          exact (flag.subspace _).add_mem hμ hslot)
    · exact Or.inl (h ▸ hμ)
  · intro j hj
    have hreserved : reservedProfile flag δ' j ≤ reservedProfile flag δ j := by
      have hout : (outsideCount flag j δ'.forms : ℝ) ≤
          (outsideCount flag j δ.forms : ℝ) + δ.count := by
        exact_mod_cast outsideCount_child_le flag j hsame
      have hres := split_reserve_decay hn hdec'
      unfold reservedProfile
      exact mul_le_mul_of_nonneg_right (by linarith only [hout, hres]) (by positivity)
    apply hreserved.trans
    by_cases hq : j < q
    · exact hδ.reserve_le j hq
    · have hout : (outsideCount flag j δ.forms : ℝ) ≤ outsideCount flag j ρ := by
        exact_mod_cast hδ.outsideCount_le (Nat.le_of_not_gt hq)
      have houtL : (outsideCount flag j δ.forms : ℝ) * (Real.sqrt 2) ^ j ≤ L :=
        (mul_le_mul_of_nonneg_right hout (by positivity)).trans (hρ j)
      unfold reservedProfile
      rw [add_mul]
      exact (add_le_add houtL le_rfl).trans (split_reserve_entry hp hp₀ (Nat.le_of_lt_succ hj))
  · intro p' hp'
    exact split_level_lt_of_count_decay hp hp' hp₀ hdec'

private theorem initial_splitState (flag : DualFlag V) (ρ : I → Dual V) {L : ℝ} (x : V)
    (hρ : has_profile_bound flag ρ L) : SplitState flag ρ L (Difference.mk x 0 ρ) 0 := by
  classical
  have hcount : (Difference.mk x 0 ρ).count ≤ outsideCount flag 0 ρ := by
    unfold Difference.count hammingWeight outsideCount
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and, flag.subspace_zero, Submodule.mem_bot] at hi ⊢
    intro hi₀
    exact hi (by simp [hi₀])
  refine ⟨?_, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, fun _ _ => Nat.zero_le _⟩
  · exact (by exact_mod_cast hcount : ((Difference.mk x 0 ρ).count : ℝ) ≤
      outsideCount flag 0 ρ).trans (by simpa only [pow_zero, mul_one] using hρ 0)
  · intro i
    right
    exact (show ρ i - ρ i ∈ flag.subspace 0 by rw [sub_self]; exact (flag.subspace _).zero_mem)

private theorem SplitState.leaf_profile {flag : DualFlag V} {ρ : I → Dual V} {L : ℝ}
    {δ : Difference V I} {q : ℕ} (hδ : SplitState flag ρ L δ q)
    (hρ : has_profile_bound flag ρ L) : has_profile_bound flag δ.forms (166 * L) := by
  intro j
  by_cases hj : j < q
  · apply le_trans _ (hδ.reserve_le j hj)
    unfold reservedProfile
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg splitReserve_nonneg (Nat.cast_nonneg _))) (by positivity)
  · have hbase : (outsideCount flag j δ.forms : ℝ) ≤ outsideCount flag j ρ := by
      exact_mod_cast hδ.outsideCount_le (Nat.le_of_not_gt hj)
    have hL : 0 ≤ L := le_trans (by positivity) (hρ j)
    calc
      _ ≤ (outsideCount flag j ρ : ℝ) * (Real.sqrt 2) ^ j :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ ≤ L := hρ j
      _ ≤ 166 * L := by linarith

private def is_leaf_expansion (flag : DualFlag V) (L : ℝ) (δ : Difference V I)
    (leaves : List (Difference V I)) : Prop :=
  (∀ d ∈ leaves, d.count ≤ 1 ∧ has_profile_bound flag d.forms (166 * L)) ∧
  ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
    δ.apply g = Difference.listSum leaves g

private theorem splitTree_exists_leaves_aux (flag : DualFlag V) (ρ : I → Dual V) (L : ℝ)
    (hρ : has_profile_bound flag ρ L) (hL : 256 * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V)
    (n : ℕ) : ∀ (δ : Difference V I) (q : ℕ), δ.count = n → SplitState flag ρ L δ q →
    ∃ leaves, is_leaf_expansion flag L δ leaves := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro δ q hδn hδ
    by_cases hleaf : δ.count ≤ 1
    · refine ⟨[δ], ?_, ?_⟩
      · intro d hd
        rw [List.mem_singleton] at hd
        subst d
        exact ⟨hleaf, hδ.leaf_profile hρ⟩
      · intro X _ _ g
        simp [Difference.listSum]
    · have hn : 2 ≤ δ.count := by omega
      obtain ⟨p, hp₀, hpm, hp⟩ := exists_split_level hn hδ.count_le hL
      have hout : (outsideCount flag p δ.forms : ℝ) ≤ outsideCount flag p ρ := by
        exact_mod_cast hδ.outsideCount_le (hδ.level_ge p hp)
      have houtL : (outsideCount flag p δ.forms : ℝ) * (Real.sqrt 2) ^ p ≤ L :=
        (mul_le_mul_of_nonneg_right hout (by positivity)).trans (hρ p)
      obtain ⟨μ, hμ, children, hchildren, hsplit⟩ :=
        exists_bounded_split flag δ hpm hn (le_split_allowance_of_profile hp houtL)
      have hbelow_exists (d : Difference V I) (hd : d ∈ children) :
          ∃ leaves, is_leaf_expansion flag L d leaves := by
        obtain ⟨hcount, hchild⟩ := hchildren d hd
        have hlt : d.count < n := by
          rw [← hδn]
          exact hcount.trans_lt (split_parameters hn).2.1
        exact ih d.count hlt d (p + 1) rfl (hδ.child hρ hn hp₀ hp hμ hcount hchild.1 hchild.2)
      let below (d : Difference V I) : List (Difference V I) :=
        if hd : d ∈ children then Classical.choose (hbelow_exists d hd) else []
      have hbelow (d : Difference V I) (hd : d ∈ children) :
          is_leaf_expansion flag L d (below d) := by
        simpa only [below, dite_eq_left hd] using Classical.choose_spec (hbelow_exists d hd)
      refine ⟨children.flatMap below, ?_, ?_⟩
      · intro d hd
        obtain ⟨d', hd', hmem⟩ := List.mem_flatMap.mp hd
        exact (hbelow d' hd').1 d hmem
      · intro X _ _ g
        rw [hsplit X g, Difference.listSum, Difference.listSum, sum_list_flatMap]
        congr 1
        exact List.map_congr_left fun d hd => (hbelow d hd).2 X g

/-- Repeated splits terminate in count-at-most-one differences. The original profile controls
each split, and the reserve bounds the profile of every leaf as in “Interpolation identities from flags”. -/
theorem exists_bounded_split_tree_leaves (flag : DualFlag V) (ρ : I → Dual V) (x : V) (L : ℝ)
    (hρ : has_profile_bound flag ρ L)
    (hL : 256 * L ≤ (Real.sqrt 2) ^ Module.finrank F2 V) :
    ∃ leaves : List (Difference V I),
      (∀ δ ∈ leaves, δ.count ≤ 1 ∧ has_profile_bound flag δ.forms (166 * L)) ∧
      ∀ (X : Type) [AddCommGroup X] [Module F2 X] (g : PointFunction V I X),
        (Difference.mk x 0 ρ).apply g = Difference.listSum leaves g :=
  splitTree_exists_leaves_aux flag ρ L hρ hL _ _ 0 rfl (initial_splitState flag ρ x hρ)

end DesignPIR.Lib.RowPoly
