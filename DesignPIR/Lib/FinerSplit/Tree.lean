import DesignPIR.Defs.Finer
import DesignPIR.Lib.RowPoly.Evaluation

/-! Evaluating split trees and the five-level allowance for their leaves. -/

namespace DesignPIR.Lib.FinerSplit

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]

theorem is_split_tree_of_getElem? (flag : DualFlag V) (δ : Difference V I)
    (p d : ℕ) (ts : List (FinerSplitTree V I)) {i : ℕ} {t : FinerSplitTree V I}
    (h : (FinerSplitTree.branch δ p d ts).is_split_tree flag) (hi : ts[i]? = some t) :
    t.is_split_tree flag := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun path ε q e us hpath => hS (i :: path) ε q e us ?_⟩
  simpa only [FinerSplitTree.subtree, hi, Option.bind_some] using hpath

omit [FiniteDimensional F2 V] [Fintype I] in
theorem branch_of_mem_pathSplits (path : List ℕ) (tree : FinerSplitTree V I)
    {δ : Difference V I} {p d : ℕ} (hm : (δ, p, d) ∈ tree.pathSplits path) :
    ∃ initial ts, tree.subtree initial = some (.branch δ p d ts) := by
  induction path generalizing tree with
  | nil => simp [FinerSplitTree.pathSplits] at hm
  | cons i path ih =>
      cases tree with
      | leaf ε => simp [FinerSplitTree.pathSplits] at hm
      | branch ε q e ts =>
          cases hi : ts[i]? with
          | none => simp [FinerSplitTree.pathSplits, hi] at hm
          | some t =>
              simp only [FinerSplitTree.pathSplits, hi, List.mem_cons] at hm
              rcases hm with h | h
              · cases h
                exact ⟨[], ts, rfl⟩
              · obtain ⟨initial, us, hpath⟩ := ih t h
                exact ⟨i :: initial, us, by simpa only [FinerSplitTree.subtree, hi,
                  Option.bind_some]⟩

/-- The root of a split tree is the sum of its leaves, with a path to every summand. -/
theorem exists_leaf_sum (flag : DualFlag V) (tree : FinerSplitTree V I)
    (htree : tree.is_split_tree flag) :
    ∃ L : List (Difference V I),
      (∀ δ ∈ L, ∃ path, tree.subtree path = some (.leaf δ)) ∧
      ∀ (k : ℕ) (Y : Type) [AddCommGroup Y] [Module F2 Y] (g : PointFunction V I Y),
        point_degree_at_most k g → tree.root.apply g = Difference.listSum L g := by
  classical
  cases tree with
  | leaf δ =>
      refine ⟨[δ], ?_, ?_⟩
      · intro ε hε
        have h : ε = δ := List.mem_singleton.mp hε
        subst ε
        exact ⟨[], rfl⟩
      · intro k Y _ _ g hg
        simp only [FinerSplitTree.root, Difference.listSum, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
  | branch δ p d ts =>
      have hsub (t : {t // t ∈ ts}) : t.val.is_split_tree flag := by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp t.property
        exact is_split_tree_of_getElem? flag δ p d ts htree hi
      have hrec (t : {t // t ∈ ts}) := exists_leaf_sum flag t.val (hsub t)
      choose L hL hs using hrec
      refine ⟨ts.attach.flatMap L, ?_, ?_⟩
      · intro ε hε
        obtain ⟨t, _, hmem⟩ := List.mem_flatMap.mp hε
        obtain ⟨path, hpath⟩ := hL t ε hmem
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp t.property
        exact ⟨i :: path, by simpa only [FinerSplitTree.subtree, hi, Option.bind_some]⟩
      · intro k Y _ _ g hg
        obtain ⟨S, hS⟩ := htree
        obtain ⟨_, _, ⟨_, _, _, _, heval, _⟩, hmap⟩ :=
          hS [] δ p d ts rfl
        change δ.apply g = _
        rw [heval k Y g hg, ← hmap]
        unfold Difference.listSum
        simp only [List.map_map, RowPoly.sum_list_flatMap]
        congr 1
        change ts.map (fun t => t.root.apply g) = _
        rw [← List.attach_map_val (f := fun t : FinerSplitTree V I => t.root.apply g)]
        exact List.map_congr_left fun t _ => hs t k Y g hg
termination_by sizeOf tree
decreasing_by
  have ht := List.sizeOf_lt_of_mem t.property
  have hts : sizeOf ts < sizeOf (FinerSplitTree.branch δ p d ts) := by
    rw [FinerSplitTree.branch.sizeOf_spec]
    omega
  subst tree
  exact ht.trans hts

private theorem admissibleBound_eq (i : ℤ) :
    admissibleBound i = (if Even i then 5 / 36 else 2 / 9) * (2 : ℝ) ^ (i / 2) := by
  unfold admissibleBound
  by_cases h : Even i
  · simp only [ite_eq_left h]
  · have hdiv : (i - 1) / 2 = i / 2 := by
      rw [Int.even_iff] at h
      omega
    simp only [ite_eq_right h, hdiv]

private theorem admissibleBound_add_five_eq (i : ℤ) :
    admissibleBound (i + 5) = (if Even i then 32 / 36 else 40 / 36) * (2 : ℝ) ^ (i / 2) := by
  rw [admissibleBound_eq]
  by_cases h : Even i
  · have h' : ¬ Even (i + 5) := by
      rw [Int.even_iff] at h ⊢
      omega
    have hdiv : (i + 5) / 2 = i / 2 + 2 := by rw [Int.even_iff] at h; omega
    rw [ite_eq_left h, ite_eq_right h', hdiv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring
  · have h' : Even (i + 5) := by
      rw [Int.even_iff] at h ⊢
      omega
    have hdiv : (i + 5) / 2 = i / 2 + 3 := by rw [Int.even_iff] at h; omega
    rw [ite_eq_right h, ite_eq_left h', hdiv, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
    ring

theorem admissibleBound_le_add_five (i : ℤ) :
    admissibleBound i ≤ admissibleBound (i + 5) := by
  rw [admissibleBound_eq, admissibleBound_add_five_eq]
  have hpow : 0 ≤ (2 : ℝ) ^ (i / 2) := by positivity
  apply mul_le_mul_of_nonneg_right _ hpow
  split <;> norm_num

/-- A first split at or above `j` fits in the difference between the two allowances. -/
theorem admissibleBound_add_rule_le_add_five {ν : ℤ} {U p d j : ℕ}
    (hrule : finer_split_rule ν U p d) (hjp : j ≤ p) :
    admissibleBound (ν - j) + (U : ℝ) / 2 + (if p = j then (d : ℝ) / 2 else 0) ≤
      admissibleBound (ν + 5 - j) := by
  let i := ν - (j : ℤ)
  let Q : ℝ := (2 : ℝ) ^ (i / 2)
  have hQ : 0 ≤ Q := by positivity
  rw [show ν + 5 - (j : ℤ) = i + 5 by dsimp [i]; ring,
    admissibleBound_add_five_eq, admissibleBound_eq]
  change (if Even i then 5 / 36 else 2 / 9) * Q + (U : ℝ) / 2 +
      (if p = j then (d : ℝ) / 2 else 0) ≤ (if Even i then 32 / 36 else 40 / 36) * Q
  obtain ⟨_, a, ⟨_, hUM⟩, hcases, _⟩ := hrule
  let M : ℕ := 2 ^ a
  change U ≤ M at hUM
  change (if 36 * U > 23 * M then (p : ℤ) = ν - 2 * (a : ℤ) ∧ d = M / 2
    else (p : ℤ) = ν - 2 * (a : ℤ) + 1 ∧ d = M / 4) at hcases
  have hUM' : (U : ℝ) ≤ M := by exact_mod_cast hUM
  have hM : (M : ℝ) = (2 : ℝ) ^ (a : ℤ) := by simp [M, zpow_natCast]
  by_cases hEq : p = j
  · rw [ite_eq_left hEq]
    split at hcases
    · obtain ⟨hlevel, hdiv⟩ := hcases
      have hi : i = 2 * (a : ℤ) := by dsimp [i]; omega
      have hEven : Even i := by rw [Int.even_iff, hi]; omega
      have hMQ : (M : ℝ) = Q := by
        rw [hM]
        dsimp only [Q]
        rw [hi, show (2 * (a : ℤ)) / 2 = a by omega]
      have hd : (d : ℝ) * 2 ≤ M := by
        exact_mod_cast (show d * 2 ≤ M by omega)
      rw [ite_eq_left hEven, ite_eq_left hEven]
      linarith only [hUM', hMQ, hd]
    · rename_i hsmall
      obtain ⟨hlevel, hdiv⟩ := hcases
      have hi : i = 2 * (a : ℤ) - 1 := by dsimp [i]; omega
      have hOdd : ¬ Even i := by rw [Int.even_iff, hi]; omega
      have hMQ : (M : ℝ) = Q * 2 := by
        rw [hM, show (a : ℤ) = i / 2 + 1 by omega, zpow_add_one₀ two_ne_zero]
      have hd : (d : ℝ) * 4 ≤ M := by
        exact_mod_cast (show d * 4 ≤ M by omega)
      have h23 : 36 * (U : ℝ) ≤ 23 * M := by
        exact_mod_cast (le_of_not_gt hsmall)
      rw [ite_eq_right hOdd, ite_eq_right hOdd]
      linarith only [h23, hMQ, hd]
  · have hxp : (a : ℤ) ≤ i / 2 := by
      dsimp [i]
      split at hcases <;> omega
    have hMQ : (M : ℝ) ≤ Q := hM ▸ zpow_le_zpow_right₀ (by norm_num) hxp
    rw [ite_eq_right hEq, add_zero]
    by_cases hEven : Even i
    · rw [ite_eq_left hEven, ite_eq_left hEven]
      linarith only [hUM', hMQ, hQ]
    · rw [ite_eq_right hEven, ite_eq_right hEven]
      linarith only [hUM', hMQ, hQ]

end DesignPIR.Lib.FinerSplit
