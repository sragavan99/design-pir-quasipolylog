import DesignPIR.Statements.Finer
import DesignPIR.Lib.FinerSplit.Arithmetic
import DesignPIR.Lib.FinerSplit.Leaf

/-! Invariants and finite construction for trees following the prescribed split rule. -/

namespace DesignPIR.Lib.FinerSplit

open Finset

variable {V I : Type} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V] [Fintype I]

/-- Above the previous split level, neither count has increased. A further split at this
node, when needed, is strictly above the previous level. -/
private def ChainState (flag : DualFlag V) (ν : ℤ) (ρ : I → Dual V) (last : ℤ)
    (δ : Difference V I) : Prop :=
  (∀ j : ℕ, last < (j : ℤ) →
    outsideCount flag j δ.forms ≤ outsideCount flag j ρ ∧
      weightedCount flag j δ.forms ≤ weightedCount flag j ρ) ∧
  (2 ≤ δ.count → last < splitLevel ν δ.count)

private theorem root_state (flag : DualFlag V) (ν : ℤ) (ρ : I → Dual V)
    (hρ : is_finer_admissible flag ν ρ) (x : V) :
    ChainState flag ν ρ (-1) (Difference.mk x 0 ρ) := by
  refine ⟨fun j _ => ⟨le_rfl, le_rfl⟩, fun hU => ?_⟩
  have hroot := count_le_outsideCount_zero flag (Difference.mk x 0 ρ)
  have hroot' : (((Difference.mk x 0 ρ).count) : ℝ) ≤ outsideCount flag 0 ρ := by
    exact_mod_cast hroot
  have hbound : (outsideCount flag 0 ρ : ℝ) ≤ admissibleCountBound ν := by
    simpa only [Nat.cast_zero, sub_zero] using outsideCount_le_admissibleCountBound flag ν ρ hρ 0
  exact (by decide : (-1 : ℤ) < 0).trans (splitLevel_pos hU (hroot'.trans hbound))

private theorem counts_at_split (flag : DualFlag V) {ν : ℤ} {ρ : I → Dual V}
    {last : ℤ} {δ : Difference V I} {p d : ℕ} (hρ : is_finer_admissible flag ν ρ)
    (hν : ν ≤ (Module.finrank F2 V : ℤ) + 1)
    (hs : ChainState flag ν ρ last δ) (hr : finer_split_rule ν δ.count p d) :
    last < (p : ℤ) ∧
      weightedCount flag p δ.forms ≤ admissibleBound (ν - p) ∧
      (outsideCount flag p δ.forms : ℝ) ≤ admissibleCountBound (ν - p) := by
  obtain ⟨hU, hp, _⟩ := finer_split_rule_iff.mp hr
  have habove : last < (p : ℤ) := by rw [hp]; exact hs.2 hU
  have hpdim : (p : ℤ) < (Module.finrank F2 V : ℤ) := by
    rw [hp]
    exact splitLevel_lt hU hν
  obtain ⟨houtside, hweight⟩ := hs.1 p habove
  have houtside' : (outsideCount flag p δ.forms : ℝ) ≤ outsideCount flag p ρ := by
    exact_mod_cast houtside
  refine ⟨habove, hweight.trans (hρ p ?_), houtside'.trans
    (outsideCount_le_admissibleCountBound flag ν ρ hρ p)⟩
  exact_mod_cast hpdim.le

private theorem next_split (flag : DualFlag V) {ν : ℤ} {ρ : I → Dual V} {last : ℤ}
    {δ : Difference V I} (hρ : is_finer_admissible flag ν ρ)
    (hν : ν ≤ (Module.finrank F2 V : ℤ) + 1)
    (hprev : -1 ≤ last) (hs : ChainState flag ν ρ last δ) (hU : 2 ≤ δ.count) :
    ∃ p d : ℕ, last < (p : ℤ) ∧ finer_split_rule ν δ.count p d ∧ finer_split_allowed flag p d δ := by
  let q := splitLevel ν δ.count
  let p := q.toNat
  let d := splitPower δ.count
  have hlt : last < q := hs.2 hU
  have hp : (p : ℤ) = q := Int.toNat_of_nonneg (by omega)
  have hr : finer_split_rule ν δ.count p d := finer_split_rule_iff.mpr ⟨hU, hp, rfl⟩
  obtain ⟨habove, hχ, hκ⟩ := counts_at_split flag hρ hν hs hr
  exact ⟨p, d, habove, hr, finer_split_allowed_of_bounds flag hν hr hχ hκ⟩

private theorem child_state (flag : DualFlag V) {ν : ℤ} {ρ : I → Dual V} {last : ℤ}
    {δ ε : Difference V I} {p d : ℕ} {S : List (Difference V I)}
    (hρ : is_finer_admissible flag ν ρ) (hν : ν ≤ (Module.finrank F2 V : ℤ) + 1)
    (hs : ChainState flag ν ρ last δ) (hr : finer_split_rule ν δ.count p d)
    (hsplit : is_finer_split_sum flag p d δ S) (hε : ε ∈ S) :
    ε.count < δ.count ∧ ChainState flag ν ρ (p : ℤ) ε := by
  obtain ⟨habove, hχ, hκ⟩ := counts_at_split flag hρ hν hs hr
  obtain ⟨_, _, _, hchild⟩ := split_estimates hr hχ hκ
  have hsplit' := hsplit
  obtain ⟨_, _, _, _, _, hchildren⟩ := hsplit'
  obtain ⟨hdec, hn⟩ := hchild ε.count (hchildren ε hε).2.1
  refine ⟨hdec, ?_, fun _ => hn⟩
  intro j hj
  obtain ⟨h₁, h₂⟩ := finer_split_child_low_counts flag (by exact_mod_cast hj) hsplit hε
  obtain ⟨h₁', h₂'⟩ := hs.1 j (habove.trans hj)
  exact ⟨h₁.trans h₁', h₂.trans h₂'⟩

/-- Each branch uses the same prescribed sum for its parent, level and power. -/
private def UsesSplits (flag : DualFlag V) (ν : ℤ)
    (S : Difference V I → ℕ → ℕ → List (Difference V I)) (tree : FinerSplitTree V I) : Prop :=
  ∀ path δ p d children, tree.subtree path = some (.branch δ p d children) →
    children ≠ [] ∧ finer_split_allowed flag p d δ ∧
    is_finer_split_sum flag p d δ (S δ p d) ∧ children.map FinerSplitTree.root = S δ p d ∧
    finer_split_rule ν δ.count p d

private theorem path_of_state (flag : DualFlag V) {ν : ℤ} {ρ : I → Dual V}
    (hρ : is_finer_admissible flag ν ρ) (hν : ν ≤ (Module.finrank F2 V : ℤ) + 1)
    {S : Difference V I → ℕ → ℕ → List (Difference V I)}
    (path : List ℕ) (tree node : FinerSplitTree V I) {last : ℤ} (hprev : -1 ≤ last)
    (htree : UsesSplits flag ν S tree) (hs : ChainState flag ν ρ last tree.root)
    (hpath : tree.subtree path = some node) :
    (∀ s ∈ tree.pathSplits path, last < (s.2.1 : ℤ)) ∧
      ((tree.pathSplits path).map fun s => s.2.1).Pairwise (· < ·) ∧
      (2 ≤ node.root.count → ∃ p d : ℕ, last < (p : ℤ) ∧
        finer_split_rule ν node.root.count p d ∧ finer_split_allowed flag p d node.root ∧
        ∀ s ∈ tree.pathSplits path, s.2.1 < p) := by
  induction path generalizing tree last with
  | nil =>
      simp only [FinerSplitTree.subtree, Option.some.injEq] at hpath
      subst tree
      simpa [FinerSplitTree.pathSplits] using (next_split flag hρ hν hprev hs)
  | cons i path ih =>
      cases tree with
      | leaf δ => simp [FinerSplitTree.subtree] at hpath
      | branch δ p d ts =>
          cases hi : ts[i]? with
          | none => simp [FinerSplitTree.subtree, hi] at hpath
          | some t =>
              have hsub : t.subtree path = some node := by
                simpa only [FinerSplitTree.subtree, hi, Option.bind_some] using hpath
              obtain ⟨_, _, hsplit, hmap, hr⟩ := htree [] δ p d ts rfl
              have htmem : t.root ∈ S δ p d :=
                hmap ▸ List.mem_map_of_mem (List.mem_of_getElem? hi)
              have htstate := (child_state flag hρ hν hs hr hsplit htmem).2
              have ht : UsesSplits flag ν S t := by
                intro q ε l k us hq
                exact htree (i :: q) ε l k us (by
                  simpa only [FinerSplitTree.subtree, hi, Option.bind_some] using hq)
              obtain ⟨habove, hincrease, hnext⟩ := ih t (last := (p : ℤ)) (by omega) ht htstate hsub
              have hp : last < (p : ℤ) := (counts_at_split flag hρ hν hs hr).1
              simp only [FinerSplitTree.pathSplits, hi, List.map_cons, List.pairwise_cons]
              refine ⟨?_, ⟨?_, hincrease⟩, ?_⟩
              · intro s hmem
                rcases List.mem_cons.mp hmem with rfl | hmem
                · exact hp
                · exact hp.trans (habove s hmem)
              · intro q hmem
                obtain ⟨s, hs, heq⟩ := List.mem_map.mp hmem
                have hq := habove s hs
                rw [← heq]
                exact_mod_cast hq
              · intro hU
                obtain ⟨q, e, hq, hqr, hqa, htail⟩ := hnext hU
                refine ⟨q, e, hp.trans hq, hqr, hqa, ?_⟩
                intro s hm
                rcases List.mem_cons.mp hm with rfl | hm
                · exact_mod_cast hq
                · exact htail s hm

private theorem exists_complete_tree (flag : DualFlag V) {ν : ℤ} {ρ : I → Dual V}
    (hρ : is_finer_admissible flag ν ρ) (hν : ν ≤ (Module.finrank F2 V : ℤ) + 1)
    (S : Difference V I → ℕ → ℕ → List (Difference V I))
    (hS : ∀ δ p d, finer_split_allowed flag p d δ →
      (S δ p d) ≠ [] ∧ is_finer_split_sum flag p d δ (S δ p d))
    (last : ℤ) (δ : Difference V I) (hprev : -1 ≤ last)
    (hs : ChainState flag ν ρ last δ) :
    ∃ tree : FinerSplitTree V I, tree.root = δ ∧ UsesSplits flag ν S tree ∧
      ∀ path ε, tree.subtree path = some (.leaf ε) → ε.count ≤ 1 := by
  classical
  generalize hn : δ.count = n
  induction n using Nat.strong_induction_on generalizing last δ with
  | ind n ih =>
      by_cases hU : 2 ≤ δ.count
      · obtain ⟨p, d, _, hr, ha⟩ := next_split flag hρ hν hprev hs hU
        obtain ⟨hnonempty, hsplit⟩ := hS δ p d ha
        have hrec (c : {c // c ∈ S δ p d}) :=
          child_state flag hρ hν hs hr hsplit c.property
        have hbelow (c : {c // c ∈ S δ p d}) :
            ∃ tree : FinerSplitTree V I, tree.root = c.val ∧ UsesSplits flag ν S tree ∧
              ∀ path ε, tree.subtree path = some (.leaf ε) → ε.count ≤ 1 :=
          ih c.val.count ((hrec c).1.trans_eq hn) (p : ℤ) c.val (by omega) (hrec c).2 rfl
        choose below hroot hbranch hleaf using hbelow
        let ts := (S δ p d).attach.map below
        have hmap : ts.map FinerSplitTree.root = S δ p d := by
          unfold ts
          rw [List.map_map]
          calc
            _ = (S δ p d).attach.map Subtype.val :=
              List.map_congr_left fun c _ => hroot c
            _ = _ := List.attach_map_subtype_val _
        have hne : ts ≠ [] := by
          intro hnil
          exact hnonempty (by simpa only [hnil, List.map_nil] using hmap.symm)
        refine ⟨.branch δ p d ts, rfl, ?_, ?_⟩
        · intro path γ q e us hpath
          cases path with
          | nil =>
              simp only [FinerSplitTree.subtree, Option.some.injEq,
                FinerSplitTree.branch.injEq] at hpath
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hpath
              exact ⟨hne, ha, hsplit, hmap, hr⟩
          | cons i path =>
              change ts[i]?.bind (fun t => t.subtree path) = some (.branch γ q e us) at hpath
              obtain ⟨t, ht, htp⟩ := Option.bind_eq_some_iff.mp hpath
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? ht)
              exact hbranch c path γ q e us htp
        · intro path ε hpath
          cases path with
          | nil => simp [FinerSplitTree.subtree] at hpath
          | cons i path =>
              change ts[i]?.bind (fun t => t.subtree path) = some (.leaf ε) at hpath
              obtain ⟨t, ht, htp⟩ := Option.bind_eq_some_iff.mp hpath
              obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? ht)
              exact hleaf c path ε htp
      · refine ⟨.leaf δ, rfl, ?_, ?_⟩
        · intro path ε p d ts hpath
          cases path <;> simp [FinerSplitTree.subtree] at hpath
        · intro path ε hpath
          cases path with
          | nil =>
              simp only [FinerSplitTree.subtree, Option.some.injEq, FinerSplitTree.leaf.injEq] at hpath
              subst ε
              omega
          | cons i path => simp [FinerSplitTree.subtree] at hpath

/-- The low-level bounds justify every prescribed split, and strict count decrease allows
the same branch rule to produce a finite complete tree. -/
theorem finer_chain_of_split (split : Statements.lem_finer_split) : Statements.lem_finer_chain := by
  classical
  intro V I _ _ _ _ flag ν ρ hν hρ x
  let δ : Difference V I := ⟨x, 0, ρ⟩
  have hstate : ChainState flag ν ρ (-1) δ := root_state flag ν ρ hρ x
  have hprev : (-1 : ℤ) ≤ -1 := le_rfl
  constructor
  · intro tree htree
    obtain ⟨hroot, ⟨S, hS⟩, hr⟩ := htree
    have huse : UsesSplits flag ν S tree := by
      intro path γ p d ts hpath
      obtain ⟨hn, ha, hsplit, hmap⟩ := hS path γ p d ts hpath
      exact ⟨hn, ha, hsplit, hmap, hr path γ p d ts hpath⟩
    have hstateTree : ChainState flag ν ρ (-1) tree.root := by rw [hroot]; exact hstate
    refine ⟨fun path node hpath => (path_of_state flag hρ hν path tree node hprev huse hstateTree hpath).2.1, ?_⟩
    intro path ε hpath hU
    obtain ⟨p, d, _, hrule, ha, hp⟩ :=
      (path_of_state flag hρ hν path tree (.leaf ε) hprev huse hstateTree hpath).2.2 hU
    exact ⟨p, d, hrule, ha, hp⟩
  · let S (ε : Difference V I) (p d : ℕ) :=
      if h : finer_split_allowed flag p d ε then Classical.choose (split V I flag p d ε h) else []
    have hS (ε : Difference V I) (p d : ℕ) (h : finer_split_allowed flag p d ε) :
        S ε p d ≠ [] ∧ is_finer_split_sum flag p d ε (S ε p d) := by
      simpa only [S, dite_eq_left h] using Classical.choose_spec (split V I flag p d ε h)
    obtain ⟨tree, hroot, huse, hleaf⟩ := exists_complete_tree flag hρ hν S hS (-1) δ hprev hstate
    refine ⟨tree, ⟨hroot, ⟨S, ?_⟩, ?_⟩, ?_, hleaf⟩
    · intro path γ p d ts hpath
      obtain ⟨hn, ha, hsplit, hmap, _⟩ := huse path γ p d ts hpath
      exact ⟨hn, ha, hsplit, hmap⟩
    · exact fun path γ p d ts hpath => (huse path γ p d ts hpath).2.2.2.2
    · intro path node hpath
      have hstateTree : ChainState flag ν ρ (-1) tree.root := by rw [hroot]; exact hstate
      exact (path_of_state flag hρ hν path tree node hprev huse hstateTree hpath).2.1

end DesignPIR.Lib.FinerSplit
