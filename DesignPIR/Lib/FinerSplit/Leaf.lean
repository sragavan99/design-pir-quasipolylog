import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerSplit.Split
import DesignPIR.Lib.FinerSplit.Tree

/-! Tracking each slot down a path in a finer split tree. -/

namespace DesignPIR.Lib.FinerSplit

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
variable [Fintype I]

private noncomputable def formWeight (flag : DualFlag V) (j : ℕ) (ξ : Dual V) : ℝ := by
  classical
  exact if ξ ∈ flag.subspace j then 0 else if ξ ∈ flag.subspace (j + 1) then 1 else 1 / 2

private theorem weightedCount_eq_sum (flag : DualFlag V) (j : ℕ) (σ : I → Dual V) :
    weightedCount flag j σ = ∑ i, formWeight flag j (σ i) := by
  classical
  unfold weightedCount outsideCount
  rw [← sum_boole, ← sum_boole, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h₀ : σ i ∈ flag.subspace j
  · have h₁ := flag.monotone_subspace (Nat.le_succ j) h₀
    simp [formWeight, h₀, h₁]
  · by_cases h₁ : σ i ∈ flag.subspace (j + 1) <;> norm_num [formWeight, h₀, h₁]

private theorem formWeight_nonneg (flag : DualFlag V) (j : ℕ) (ξ : Dual V) :
    0 ≤ formWeight flag j ξ := by
  unfold formWeight
  split_ifs <;> norm_num

private theorem formWeight_le_one (flag : DualFlag V) (j : ℕ) (ξ : Dual V) :
    formWeight flag j ξ ≤ 1 := by
  unfold formWeight
  split_ifs <;> norm_num

private theorem half_le_formWeight_of_not_mem (flag : DualFlag V) (j : ℕ) {ξ : Dual V}
    (h : ξ ∉ flag.subspace j) : 1 / 2 ≤ formWeight flag j ξ := by
  unfold formWeight
  rw [ite_eq_right h]
  split_ifs <;> norm_num

private theorem formWeight_add_of_mem (flag : DualFlag V) (j : ℕ) (ξ μ : Dual V)
    (hμ : μ ∈ flag.subspace j) : formWeight flag j (ξ + μ) = formWeight flag j ξ := by
  have hequiv (q : ℕ) (hq : j ≤ q) : ξ + μ ∈ flag.subspace q ↔ ξ ∈ flag.subspace q := by
    have hμ' := flag.monotone_subspace hq hμ
    refine ⟨fun h => ?_, fun h => (flag.subspace q).add_mem h hμ'⟩
    simpa only [add_sub_cancel_right] using (flag.subspace q).sub_mem h hμ'
  by_cases h₀ : ξ ∈ flag.subspace j
  · have h₀' := (hequiv j le_rfl).2 h₀
    simp only [formWeight, ite_eq_left h₀, ite_eq_left h₀']
  · have h₀' : ξ + μ ∉ flag.subspace j := fun h => h₀ ((hequiv j le_rfl).1 h)
    by_cases h₁ : ξ ∈ flag.subspace (j + 1)
    · have h₁' := (hequiv (j + 1) (Nat.le_succ j)).2 h₁
      simp only [formWeight, ite_eq_right h₀, ite_eq_right h₀', ite_eq_left h₁, ite_eq_left h₁']
    · have h₁' : ξ + μ ∉ flag.subspace (j + 1) :=
        fun h => h₁ ((hequiv (j + 1) (Nat.le_succ j)).1 h)
      simp only [formWeight, ite_eq_right h₀, ite_eq_right h₀', ite_eq_right h₁, ite_eq_right h₁']

private abbrev LegalChild (flag : DualFlag V) (p d : ℕ) (δ ε : Difference V I) : Prop :=
  ∃ children, is_finer_split_sum flag p d δ children ∧ ε ∈ children

private def LegalPath (flag : DualFlag V) :
    List (Difference V I × ℕ × ℕ) → Difference V I → Difference V I → Prop
  | [], start, terminal => terminal = start
  | (δ, p, d) :: tail, start, terminal =>
    start = δ ∧ ∃ ε, LegalChild flag p d δ ε ∧ LegalPath flag tail ε terminal

private theorem legalPath_of_subtree (flag : DualFlag V) (path : List ℕ)
    (tree node : FinerSplitTree V I) (hsplit : tree.is_split_tree flag)
    (hnode : tree.subtree path = some node) :
    LegalPath flag (tree.pathSplits path) tree.root node.root := by
  induction path generalizing tree with
  | nil =>
      simp only [FinerSplitTree.subtree, Option.some.injEq] at hnode
      subst tree
      rfl
  | cons i path ih =>
      cases tree with
      | leaf δ => simp [FinerSplitTree.subtree] at hnode
      | branch δ p d ts =>
          cases hi : ts[i]? with
          | none => simp [FinerSplitTree.subtree, hi] at hnode
          | some t =>
              have htail : t.subtree path = some node := by
                simpa only [FinerSplitTree.subtree, hi, Option.bind_some] using hnode
              obtain ⟨S, hS⟩ := hsplit
              obtain ⟨_, _, hl, hmap⟩ := hS [] δ p d ts rfl
              have hmem : t.root ∈ S δ p d :=
                hmap ▸ List.mem_map_of_mem (List.mem_of_getElem? hi)
              simp only [FinerSplitTree.pathSplits, hi, FinerSplitTree.root, LegalPath]
              exact ⟨trivial, t.root, ⟨_, hl, hmem⟩, ih t
                (is_split_tree_of_getElem? flag δ p d ts ⟨S, hS⟩ hi) htail⟩

private theorem low_move (flag : DualFlag V) {p d j : ℕ} {δ ε : Difference V I}
    (hpj : p < j) (h : LegalChild flag p d δ ε) (i : I) :
    (δ.forms i ∈ flag.subspace j → ε.forms i ∈ flag.subspace j) ∧
    formWeight flag j (ε.forms i) ≤ formWeight flag j (δ.forms i) := by
  classical
  by_cases heq : ε.forms i = δ.forms i
  · simp [heq]
  · obtain ⟨_, ⟨_, _, μ, hμ, _, hslots⟩, hm⟩ := h
    have hμ' := flag.monotone_subspace (Nat.succ_le_of_lt hpj) hμ
    rcases ((hslots ε hm).2.2.2 i heq).2.1 with hrep | hsum
    · rw [hrep]
      exact ⟨fun _ => hμ', by
        simp only [formWeight, ite_eq_left hμ']
        rcases formWeight_nonneg flag j (δ.forms i) with hle
        exact hle⟩
    · rw [hsum, formWeight_add_of_mem flag j _ μ hμ']
      exact ⟨fun hi => (flag.subspace j).add_mem hi hμ', le_rfl⟩

private theorem low_path (flag : DualFlag V) (j : ℕ) (splits : List (Difference V I × ℕ × ℕ))
    (δ ε : Difference V I) (h : LegalPath flag splits δ ε)
    (hlow : ∀ s ∈ splits, s.2.1 < j) :
    outsideCount flag j ε.forms ≤ outsideCount flag j δ.forms ∧
    weightedCount flag j ε.forms ≤ weightedCount flag j δ.forms := by
  classical
  induction splits generalizing δ with
  | nil =>
      change ε = δ at h
      subst ε
      exact ⟨le_rfl, le_rfl⟩
  | cons s tail ih =>
      obtain ⟨parent, p, d⟩ := s
      obtain ⟨hstart, child, hs, ht⟩ := h
      subst δ
      obtain ⟨hout, hweight⟩ := ih child ht (fun s hm => hlow s (List.mem_cons_of_mem _ hm))
      have hlow₀ := hlow (parent, p, d) (List.mem_cons_self ..)
      refine ⟨hout.trans ?_, hweight.trans ?_⟩
      · apply card_le_card
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hi ∘ (low_move flag hlow₀ hs i).1
      · rw [weightedCount_eq_sum, weightedCount_eq_sum]
        exact sum_le_sum fun i _ => (low_move flag hlow₀ hs i).2

/-- A split below the comparison level can only decrease both counts. -/
theorem finer_split_child_low_counts (flag : DualFlag V) {j p d : ℕ}
    {δ ε : Difference V I} {children : List (Difference V I)}
    (hpj : p < j) (hs : is_finer_split_sum flag p d δ children) (hm : ε ∈ children) :
    outsideCount flag j ε.forms ≤ outsideCount flag j δ.forms ∧
      weightedCount flag j ε.forms ≤ weightedCount flag j δ.forms :=
  low_path flag j [(δ, p, d)] δ ε ⟨rfl, ε, ⟨children, hs, hm⟩, rfl⟩ (by
    intro s hmem
    rw [List.mem_singleton.mp hmem]
    exact hpj)

private theorem protected_path (flag : DualFlag V) (j : ℕ) (splits : List (Difference V I × ℕ × ℕ))
    (δ ε : Difference V I) (h : LegalPath flag splits δ ε)
    (hlevels : ∀ s ∈ splits, j ≤ s.2.1) (i : I)
    (hi : δ.forms i ∈ flag.subspace j) (hzero : δ.forms i δ.direction = 0) :
    ε.forms i = δ.forms i := by
  classical
  induction splits generalizing δ with
  | nil =>
      change ε = δ at h
      rw [h]
  | cons s tail ih =>
      obtain ⟨parent, p, d⟩ := s
      obtain ⟨hstart, child, ⟨_, ⟨v, hv, _, _, _, hslots⟩, hm⟩, ht⟩ := h
      subst δ
      have hchild := hslots child hm
      have heq : child.forms i = parent.forms i := by
        by_contra hc
        have hdet := mem_detectedRows.mp ((hchild.2.2.2 i hc).1)
        rw [hzero] at hdet
        exact zero_ne_one hdet
      have hv₀ : parent.forms i v = 0 := (Submodule.mem_dualCoannihilator _).mp hv _
        (flag.monotone_subspace (hlevels (parent, p, d) (List.mem_cons_self ..)) hi)
      have hchild₀ : child.forms i child.direction = 0 := by
        rcases hchild.1 with hdir | hdir | hdir
        · rw [heq, hdir, hzero]
        · rw [heq, hdir, hv₀]
        · rw [heq, hdir, map_add, hzero, hv₀, add_zero]
      exact (ih child ht (fun s hm => hlevels s (List.mem_cons_of_mem _ hm))
        (heq ▸ hi) hchild₀).trans heq

private theorem high_tail (flag : DualFlag V) (j : ℕ) (splits : List (Difference V I × ℕ × ℕ))
    (δ ε : Difference V I) (h : LegalPath flag splits δ ε)
    (hlevels : ∀ s ∈ splits, j < s.2.1) (i : I) :
    formWeight flag j (ε.forms i) ≤ max (formWeight flag j (δ.forms i)) (1 / 2) := by
  classical
  induction splits generalizing δ with
  | nil =>
      change ε = δ at h
      rw [h]
      exact le_max_left _ _
  | cons s tail ih =>
      obtain ⟨parent, p, d⟩ := s
      obtain ⟨hstart, child, hs, ht⟩ := h
      subst δ
      apply (ih child ht (fun s hm => hlevels s (List.mem_cons_of_mem _ hm))).trans
      apply max_le _ (le_max_right _ _)
      by_cases heq : child.forms i = parent.forms i
      · rw [heq]
        exact le_max_left _ _
      · obtain ⟨_, ⟨_, _, _, _, _, hslots⟩, hm⟩ := hs
        have hnot := ((hslots child hm).2.2.2 i heq).2.2
        have hjp : j + 1 ≤ p := hlevels (parent, p, d) (List.mem_cons_self ..)
        have hnot' : child.forms i ∉ flag.subspace (j + 1) :=
          fun h => hnot (flag.monotone_subspace hjp h)
        have hnot'' : child.forms i ∉ flag.subspace j :=
          fun h => hnot' (flag.monotone_subspace (Nat.le_succ j) h)
        simp only [formWeight, ite_eq_right hnot', ite_eq_right hnot'']
        exact le_max_right _ _

private theorem high_path (flag : DualFlag V) (j : ℕ) (tail : List (Difference V I × ℕ × ℕ))
    (δ child ε : Difference V I) (p d : ℕ) (hs : LegalChild flag p d δ child)
    (ht : LegalPath flag tail child ε) (hp : j ≤ p) (hlevels : ∀ s ∈ tail, p < s.2.1) :
    weightedCount flag j ε.forms ≤ weightedCount flag j δ.forms + (δ.count : ℝ) / 2 +
      if p = j then (d : ℝ) / 2 else 0 := by
  classical
  let C := univ.filter fun i => child.forms i ≠ δ.forms i
  have hC : C.card ≤ d := by
    obtain ⟨_, ⟨_, _, _, _, _, hslots⟩, hm⟩ := hs
    exact (hslots child hm).2.2.1
  let bonus (i : I) : ℝ := if i ∈ δ.detectedRows then 1 / 2 else 0
  let extra (i : I) : ℝ := if p = j ∧ i ∈ C then 1 / 2 else 0
  have hbonus : (∑ i : I, bonus i) = (δ.count : ℝ) / 2 := by
    simp only [bonus, ← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    rw [show univ.filter (· ∈ δ.detectedRows) = δ.detectedRows by ext i; simp,
      card_detectedRows]
  have hextra : (∑ i : I, extra i) ≤ if p = j then (d : ℝ) / 2 else 0 := by
    by_cases hpj : p = j
    · simp only [extra, hpj, true_and, ite_true, ← sum_filter, sum_const, nsmul_eq_mul,
        mul_one_div]
      rw [show univ.filter (· ∈ C) = C by ext i; simp]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hC) (by norm_num)
    · simp [extra, hpj]
  have hpoint (i : I) :
      formWeight flag j (ε.forms i) ≤ formWeight flag j (δ.forms i) + bonus i + extra i := by
    have htail := high_tail flag j tail child ε ht (fun s hm => hp.trans_lt (hlevels s hm)) i
    by_cases hi : δ.forms i ∈ flag.subspace j ∧ i ∉ δ.detectedRows
    · have hzero : δ.forms i δ.direction = 0 := by
        rcases f2_eq_zero_or_one (δ.forms i δ.direction) with h | h
        · exact h
        · exact (hi.2 (mem_detectedRows.mpr h)).elim
      have heq := protected_path flag j ((δ, p, d) :: tail) δ ε
        ⟨rfl, child, hs, ht⟩ (by
          intro s hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hp
          · exact hp.trans (hlevels s hm).le) i hi.1 hzero
      rw [heq]
      have hb : 0 ≤ bonus i := by unfold bonus; split <;> norm_num
      have hx : 0 ≤ extra i := by unfold extra; split <;> norm_num
      linarith only [hb, hx]
    · have hnonneg := formWeight_nonneg flag j (δ.forms i)
      have hfloor : (1 / 2 : ℝ) ≤ formWeight flag j (δ.forms i) + bonus i := by
        by_cases hi' : i ∈ δ.detectedRows
        · simp only [bonus, ite_eq_left hi']
          linarith only [hnonneg]
        · have hnot : δ.forms i ∉ flag.subspace j := fun h => hi ⟨h, hi'⟩
          simpa only [bonus, ite_eq_right hi', add_zero] using
            half_le_formWeight_of_not_mem flag j hnot
      have hb : 0 ≤ bonus i := by unfold bonus; split <;> norm_num
      have hx : 0 ≤ extra i := by unfold extra; split <;> norm_num
      apply htail.trans
      apply max_le _ (by linarith only [hfloor, hx])
      by_cases heq : child.forms i = δ.forms i
      · rw [heq]
        linarith only [hb, hx]
      · by_cases hpj : p = j
        · have hCi : i ∈ C := mem_filter.mpr ⟨mem_univ _, heq⟩
          have htop := formWeight_le_one flag j (child.forms i)
          simp only [extra, hpj, hCi, and_self, ite_true]
          linarith only [htop, hfloor]
        · obtain ⟨_, ⟨_, _, _, _, _, hslots⟩, hm⟩ := hs
          have hnot := ((hslots child hm).2.2.2 i heq).2.2
          have hjp : j + 1 ≤ p := by omega
          have hnot' : child.forms i ∉ flag.subspace (j + 1) :=
            fun h => hnot (flag.monotone_subspace hjp h)
          have hnot'' : child.forms i ∉ flag.subspace j :=
            fun h => hnot' (flag.monotone_subspace (Nat.le_succ j) h)
          have hw : formWeight flag j (child.forms i) = 1 / 2 := by
            simp only [formWeight, ite_eq_right hnot', ite_eq_right hnot'']
          rw [hw]
          linarith only [hfloor, hx]
  rw [weightedCount_eq_sum, weightedCount_eq_sum]
  calc
    (∑ i : I, formWeight flag j (ε.forms i)) ≤
        ∑ i : I, (formWeight flag j (δ.forms i) + bonus i + extra i) :=
      sum_le_sum fun i _ => hpoint i
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, hbonus]
      exact add_le_add_right hextra _

private theorem first_high (flag : DualFlag V) (j : ℕ) (splits : List (Difference V I × ℕ × ℕ))
    (δ ε : Difference V I) (h : LegalPath flag splits δ ε)
    (hlevels : (splits.map fun s => s.2.1).Pairwise (· < ·))
    (γ : Difference V I) (q e : ℕ) (hfind : splits.find? (fun s => decide (j ≤ s.2.1)) = some (γ, q, e)) :
    weightedCount flag j ε.forms ≤ weightedCount flag j δ.forms + (γ.count : ℝ) / 2 +
      if q = j then (e : ℝ) / 2 else 0 := by
  classical
  induction splits generalizing δ with
  | nil => simp at hfind
  | cons s tail ih =>
      obtain ⟨parent, p, d⟩ := s
      obtain ⟨hstart, child, hs, ht⟩ := h
      subst δ
      simp only [List.map_cons, List.pairwise_cons] at hlevels
      by_cases hp : j ≤ p
      · simp only [List.find?_cons, hp, decide_true, Option.some.injEq] at hfind
        cases hfind
        exact high_path flag j tail _ child ε _ _ hs ht hp fun s hm =>
          hlevels.1 s.2.1 (List.mem_map_of_mem hm)
      · simp only [List.find?_cons, hp, decide_false] at hfind
        obtain ⟨children, hs, hm⟩ := hs
        have hlow := finer_split_child_low_counts flag (lt_of_not_ge hp) hs hm
        exact (ih child ht hlevels.2 hfind).trans
          (add_le_add_left (add_le_add_left hlow.2 _) _)

/-- Below the comparison level, forms keep or decrease their contribution. At and above
that level, protected slots stay fixed and only the first split can contribute a full unit. -/
theorem finer_leaf_bounds : Statements.lem_finer_leaf := by
  intro V I _ _ _ _ flag tree hsplit path node j hnode _
  have hpath := legalPath_of_subtree flag path tree node hsplit hnode
  refine ⟨low_path flag j _ _ _ hpath, ?_⟩
  intro hlevels _ δ p d hfind
  exact first_high flag j _ _ _ hpath (hlevels path node hnode) δ p d hfind

end DesignPIR.Lib.FinerSplit
