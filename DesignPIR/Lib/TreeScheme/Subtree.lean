import DesignPIR.Statements.Tasks
import DesignPIR.Lib.Legacy.Statements.Tasks
import DesignPIR.Statements.TPrivate
import DesignPIR.Lib.TreeScheme.RepeatOrdering
import DesignPIR.Lib.TreeScheme.Schemes

/-! The induction on a server tree, including the leaf algorithms and the seed length. -/

namespace DesignPIR.Lib.TreeScheme

open Finset

variable {r : ℕ}

private abbrev LevelAlphabet (L : LevelData r) (ℓ : Fin r) := L.Alphabet ℓ.val ℓ.isLt.le
private abbrev LevelComponents (counts : Fin r → ℕ) (ℓ : Fin r) := Fin (counts ℓ)
private abbrev LevelAnswer (L : LevelData r) (ℓ : Fin r) :=
  TableCoordinate (LevelAlphabet L ℓ) (L.answerDictionary ℓ)
private abbrev RootArray (L : LevelData r) (D : ℕ) := (Fin D → L.RootAlphabet) → F2
private abbrev LevelArrays (L : LevelData r) (counts : Fin r → ℕ) (ℓ : Fin r) (D : ℕ) :=
  ProductArrays (LevelAlphabet L ℓ) D (LevelComponents counts ℓ)
private abbrev LevelTarget (L : LevelData r) (counts : Fin r → ℕ) (ℓ : Fin r) (D : ℕ) :=
  ProductSelectors (LevelAlphabet L ℓ) D (LevelComponents counts ℓ)

private theorem design_terms_nonempty {X : Type} [Fintype X] [DecidableEq X]
    (F : MLPoly X) (hF : IsDesign F) : F.terms.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hz (l : X → F2) (y : Finset X → F2) : F l y = 0 := by
    simpa only [h, sum_empty] using congrFun (congrFun (BooleanCube.eq_sum_terms F) l) y
  have hbad := congrFun (congrFun hF (fun _ => 1)) 0
  simp [diff, hz] at hbad

private theorem alphabet_nonempty (L : LevelData r) (hL : L.Valid) (n : ℕ) (hn : n ≤ r) :
    Nonempty (L.Alphabet n hn) := by
  classical
  induction n with
  | zero =>
    change Nonempty L.RootAlphabet
    exact (@Fintype.card_pos_iff L.RootAlphabet L.rootFintype).mp
      (lt_of_lt_of_le (by decide : 0 < 2) hL.2.1)
  | succ n ih =>
    let ℓ : Fin r := ⟨n, hn⟩
    obtain ⟨hF, hU, _, _, hne, _, _⟩ := hL.2.2 ℓ
    obtain ⟨m, hm⟩ := design_terms_nonempty (L.design ℓ) hF
    obtain ⟨u, hu⟩ := hne m hm
    obtain ⟨letter⟩ := ih (Nat.le_of_succ_le hn)
    have hu' := hU (mem_biUnion.mpr ⟨m, hm, hu⟩)
    exact ⟨⟨⟨u, hu'⟩, fun _ => letter⟩⟩

private theorem card_tableCoordinate {X Alphabet : Type} [DecidableEq X]
    [Fintype Alphabet] (S : Finset (Finset X)) :
    Fintype.card (TableCoordinate Alphabet S) = cost (Fintype.card Alphabet) S := by
  classical
  rw [Fintype.card_sigma, cost]
  simp only [Fintype.card_fun, Fintype.card_coe]
  exact S.sum_attach (fun u => Fintype.card Alphabet ^ u.card)

private theorem componentCount_succ (L : LevelData r) (ℓ : Fin r) :
    L.componentCount (ℓ.val + 1) ℓ.isLt =
      L.componentCount ℓ.val ℓ.isLt.le * L.answerCount ℓ := by
  unfold LevelData.componentCount
  rw [Fin.prod_univ_castSucc]
  rfl

private noncomputable def childComponentEquiv (L : LevelData r) (counts : Fin r → ℕ)
    (ℓ : Fin r) (hNext : ℓ.val + 1 < r)
    (hCount : counts ⟨ℓ.val + 1, hNext⟩ = counts ℓ * L.answerCount ℓ) :
    LevelComponents counts ⟨ℓ.val + 1, hNext⟩ ≃ LevelComponents counts ℓ × LevelAnswer L ℓ := by
  classical
  apply Fintype.equivOfCardEq
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_tableCoordinate]
  exact hCount

/-- Sum the sizes of the query tables at the internal nodes of a subtree. -/
def subtreeSeedBits (L : LevelData r) (counts : Fin r → ℕ) : ServerTree → ℕ → ℕ
  | .nil, _ => 0
  | .node _ left right, ℓ =>
    (if h : ℓ < r then counts ⟨ℓ, h⟩ * L.queryCount ⟨ℓ, h⟩ else 0) +
      subtreeSeedBits L counts left (ℓ + 1) + subtreeSeedBits L counts right (ℓ + 1)

private theorem subtreeSeedBits_eq_treeSeedBits (L : LevelData r) (T : ServerTree) (ℓ : ℕ) :
    subtreeSeedBits L (fun j => L.componentCount j.val j.isLt.le) T ℓ = L.treeSeedBits T ℓ := by
  induction T generalizing ℓ with
  | nil => rfl
  | node _ _ _ ihL ihR => simp only [subtreeSeedBits, LevelData.treeSeedBits, ihL, ihR]

private theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem fork_seed {L : LevelData r} (counts : Fin r → ℕ) (ℓ : Fin r) (l u : ServerTree)
    {Parent Left Right : Type} [Fintype Parent] [Fintype Left] [Fintype Right]
    (parentSeed : Fintype.card Parent = 2 ^
      (counts ℓ * L.queryCount ℓ))
    (leftSeed : Nonempty (Left ≃ Bits (subtreeSeedBits L counts l (ℓ.val + 1))))
    (rightSeed : Nonempty (Right ≃ Bits (subtreeSeedBits L counts u (ℓ.val + 1)))) :
    Nonempty (Parent × Left × Right ≃ Bits (subtreeSeedBits L counts (.node () l u) ℓ.val)) := by
  classical
  obtain ⟨eL⟩ := leftSeed
  obtain ⟨eR⟩ := rightSeed
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod, parentSeed, Fintype.card_congr eL,
    Fintype.card_congr eR, card_bits, card_bits, card_bits, subtreeSeedBits,
    dite_eq_left ℓ.isLt, pow_add, pow_add, mul_assoc]

private noncomputable def productTaskLinear {Alphabet DB I : Type}
    [Fintype Alphabet] [Finite DB] [Finite I] [AddCommGroup DB] [Module F2 DB]
    {D : ℕ} (hD : 1 ≤ D) (ξ : DB →ₗ[F2] ProductArrays Alphabet D I)
    (τ : ProductSelectors Alphabet D I) : DB →ₗ[F2] (I → F2) where
  toFun db := productTask Alphabet D I hD (fun κ db => ξ db κ) db τ
  map_add' x y := by
    funext κ
    simp only [productTask, map_add, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a x := by
    funext κ
    simp only [productTask, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_sum, mul_assoc]

/-- The induction assertion for a subtree at absolute depth ℓ. Its task arrays are
linear images of its database. -/
private def SubtreeScheme (L : LevelData r) (counts : Fin r → ℕ) (start : ℕ)
    (Array : Type) [Finite Array] [AddCommGroup Array] [Module F2 Array] (T : ServerTree) : Prop :=
  ∀ (ℓ : Fin r), start ≤ ℓ.val → ℓ.val + T.height ≤ r → T ≠ .nil →
    ∀ (D : ℕ) (hD : 1 ≤ D), D ≤ L.width ℓ →
      ∀ (ξ : Array →ₗ[F2] LevelArrays L counts ℓ D),
        ∃ P : Scheme Array (LevelTarget L counts ℓ D)
            (LevelComponents counts ℓ → F2) T.numLeaves,
          P.Correct (productTask (LevelAlphabet L ℓ) D (LevelComponents counts ℓ) hD
            (fun κ db => ξ db κ)) ∧
          P.TPrivate (T.numLeaves - 1) ∧ P.LinearReconstructionVector ∧
          (∀ b, ∃ j : Fin r, ℓ.val + T.leafDepth b = j.val + 1 ∧
            SubtreeLeafAnswers L (counts j) id P b j) ∧
          Nonempty (P.Seed ≃ Bits (subtreeSeedBits L counts T ℓ.val))

private theorem child_scheme {Array Tgt Val : Type} [Finite Array]
    [AddCommGroup Array] [Module F2 Array] (L : LevelData r) (hL : L.Valid)
    (counts : Fin r → ℕ) (start : ℕ)
    (hCounts : ∀ (ℓ : Fin r) (h : ℓ.val + 1 < r), start ≤ ℓ.val →
      counts ⟨ℓ.val + 1, h⟩ = counts ℓ * L.answerCount ℓ)
    (ℓ : Fin r) (hStart : start ≤ ℓ.val) (P : Scheme Array Tgt Val 2)
    (b : Fin 2) (hP : SubtreeLeafAnswers L (counts ℓ) id P b ℓ) (T : ServerTree)
    (hT : ℓ.val + 1 + T.height ≤ r) (ih : SubtreeScheme L counts start Array T) :
    ∃ Q : Scheme Array (Bits (P.qlen b)) (Bits (P.alen b)) T.numLeaves,
      Q.Correct (P.answer b) ∧ Q.TPrivate (T.numLeaves - 1) ∧
      (∀ k, ∃ j : Fin r, ℓ.val + 1 + T.leafDepth k = j.val + 1 ∧
        SubtreeLeafAnswers L (counts j) id Q k j) ∧
      Nonempty (Q.Seed ≃ Bits (subtreeSeedBits L counts T (ℓ.val + 1))) := by
  classical
  cases T with
  | nil =>
    refine ⟨leafScheme P b, leafScheme_correct P b, leafScheme_tPrivate P b,
      fun k => ⟨ℓ, by simp [ServerTree.leafDepth], leafScheme_leafAnswers L id P b ℓ hP k⟩,
      ⟨Fintype.equivOfCardEq ?_⟩⟩
    change Fintype.card Unit = Fintype.card (Bits 0)
    rw [card_bits]
    decide
  | node side left right =>
    have hNext : ℓ.val + 1 < r := by
      change ℓ.val + 1 + (max left.height right.height + 1) ≤ r at hT
      omega
    let next : Fin r := ⟨ℓ.val + 1, hNext⟩
    obtain ⟨_, hU, _, hD, hne, hdeg, hWidth⟩ := hL.2.2 ℓ
    obtain ⟨_, _, qCoord, aCoord, arrays, hAnswer⟩ := hP
    let e := childComponentEquiv L counts ℓ hNext (hCounts ℓ hNext hStart)
    let ξ : Array →ₗ[F2] LevelArrays L counts next (L.degree ℓ) :=
      LinearMap.pi fun κ =>
        (repeatArray (L.design ℓ) (L.queryDictionary ℓ) (L.answerDictionary ℓ) hU hne hdeg
          (e κ).2).comp ((LinearMap.proj (e κ).1).comp arrays)
    let τ : Bits (P.qlen b) → LevelTarget L counts next (L.degree ℓ) :=
      fun q κ _ => tableSelector (fun u => q (qCoord ((e κ).1, u)))
    let value : (LevelComponents counts next → F2) → Bits (P.alen b) :=
      fun values j => values (e.symm (aCoord.symm j))
    obtain ⟨Q, hCorrect, hPrivate, _, hLeaf, hSeed⟩ :=
      ih next (hStart.trans (Nat.le_succ _)) hT (by simp) (L.degree ℓ) hD (hWidth hNext) ξ
    let Q' := adaptScheme Q id τ value
    refine ⟨Q', ?_, adaptScheme_tPrivate Q id τ value hPrivate, ?_, hSeed⟩
    · have hcorrect := adaptScheme_correct Q id τ value hCorrect
      refine fun db q ω => (hcorrect db q ω).trans ?_
      funext j
      obtain ⟨⟨κ, c⟩, rfl⟩ := aCoord.surjective j
      rw [hAnswer]
      have hArray : ξ db (e.symm (κ, c)) =
          repeatArray (L.design ℓ) (L.queryDictionary ℓ) (L.answerDictionary ℓ) hU hne hdeg c
            (arrays db κ) := by
        change repeatArray (L.design ℓ) (L.queryDictionary ℓ) (L.answerDictionary ℓ)
          hU hne hdeg (e (e.symm (κ, c))).2 (arrays db (e (e.symm (κ, c))).1) = _
        rw [Equiv.apply_symm_apply]
      simp only [value, productTask, id_eq, Equiv.symm_apply_apply, hArray, τ,
        Equiv.apply_symm_apply]
      have hRep := (designAnswer_eq_product (L.design ℓ) (L.queryDictionary ℓ)
        (L.answerDictionary ℓ) hU hne hdeg c (arrays db κ) (fun u => q (qCoord (κ, u)))).symm
      refine Eq.trans ?_ hRep
      apply sum_congr
      · ext g
        exact ⟨fun _ => mem_univ g, fun _ => mem_univ g⟩
      · intro _ _
        rfl
    · intro k
      obtain ⟨j, hj, hLeaf⟩ := hLeaf k
      exact ⟨j, hj, adaptScheme_leafAnswers L id Q id τ value k j hLeaf⟩

private theorem build_subtree {Array : Type} [Finite Array] [AddCommGroup Array] [Module F2 Array]
    (hDesign : Legacy.Statements.thm_design_to_pir_2) (hFork : Statements.prop_fork)
    (L : LevelData r) (hL : L.Valid) (counts : Fin r → ℕ) (start : ℕ)
    (hCounts : ∀ (ℓ : Fin r) (h : ℓ.val + 1 < r), start ≤ ℓ.val →
      counts ⟨ℓ.val + 1, h⟩ = counts ℓ * L.answerCount ℓ)
    (T : ServerTree) : SubtreeScheme L counts start Array T := by
  classical
  induction T with
  | nil =>
    intro _ _ _ h
    exact (h rfl).elim
  | node t left right ihL ihR =>
    cases t
    intro ℓ hStart hHeight _ D hD hWidth ξ
    let diamond := (alphabet_nonempty L hL ℓ.val ℓ.isLt.le).some
    obtain ⟨hF, hU, hA, _, _, _, _⟩ := hL.2.2 ℓ
    obtain ⟨P, hCorrect, _, hPrivate, hLength, _, _, hSeed, _, qCoord, aCoord, _, hAnswers, _⟩ :=
      hDesign (L.width ℓ) (L.design ℓ) hF (L.queryDictionary ℓ) (L.answerDictionary ℓ) hU hA
        (LevelAlphabet L ℓ) diamond Array (LevelComponents counts ℓ) D hD hWidth
        (fun κ db => ξ db κ)
    have hParent (b : Fin 2) : SubtreeLeafAnswers L (counts ℓ) id P b ℓ := by
      refine ⟨?_, ?_, qCoord b, aCoord b, (padArrays hWidth diamond).comp ξ, hAnswers b⟩
      · simpa only [LevelData.queryCount, LevelData.alphabetSize, Fintype.card_fin] using
          (hLength b).1
      · simpa only [LevelData.answerCount, LevelData.alphabetSize, Fintype.card_fin] using
          (hLength b).2
    have hLeft : ℓ.val + 1 + left.height ≤ r := by
      have h := Nat.le_max_left left.height right.height
      change ℓ.val + (max left.height right.height + 1) ≤ r at hHeight
      omega
    have hRight : ℓ.val + 1 + right.height ≤ r := by
      have h := Nat.le_max_right left.height right.height
      change ℓ.val + (max left.height right.height + 1) ≤ r at hHeight
      omega
    obtain ⟨P₁, hCorrect₁, hPrivacy₁, hLeaf₁, hSeed₁⟩ :=
      child_scheme L hL counts start hCounts ℓ hStart P 0 (hParent 0) left hLeft ihL
    obtain ⟨P₂, hCorrect₂, hPrivacy₂, hLeaf₂, hSeed₂⟩ :=
      child_scheme L hL counts start hCounts ℓ hStart P 1 (hParent 1) right hRight ihR
    let f := productTaskLinear hD ξ
    obtain ⟨Q, hPrivacy, hInherit₁, hInherit₂, ⟨eQ⟩, hForkCorrect⟩ :=
      hFork _ _ _ (fun db t => f t db) _ _ left.numLeaves_pos right.numLeaves_pos
        P P₁ P₂ hPrivate hPrivacy₁ hPrivacy₂
    have hLeaf (b : Fin ((.node () left right : ServerTree).numLeaves)) :
        ∃ j : Fin r, ℓ.val + ServerTree.leafDepth (.node () left right) b = j.val + 1 ∧
          SubtreeLeafAnswers L (counts j) id Q b j := by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) b
      · obtain ⟨j, hj, h⟩ := hLeaf₁ k
        refine ⟨j, ?_, inheritsAnswers_leafAnswers L id Q P₁ _ hInherit₁ k j h⟩
        have hDepth : ServerTree.leafDepth (.node () left right) (Fin.castAdd right.numLeaves k) =
            ServerTree.leafDepth left k + 1 :=
          Fin.addCases_left (motive := fun _ => ℕ) k
        change ℓ.val + ServerTree.leafDepth (.node () left right)
          (Fin.castAdd right.numLeaves k) = _
        rw [hDepth, ← Nat.add_assoc, Nat.add_right_comm]
        exact hj
      · obtain ⟨j, hj, h⟩ := hLeaf₂ k
        refine ⟨j, ?_, inheritsAnswers_leafAnswers L id Q P₂ _ hInherit₂ k j h⟩
        have hDepth : ServerTree.leafDepth (.node () left right) (Fin.natAdd left.numLeaves k) =
            ServerTree.leafDepth right k + 1 :=
          Fin.addCases_right (motive := fun _ => ℕ) k
        change ℓ.val + ServerTree.leafDepth (.node () left right)
          (Fin.natAdd left.numLeaves k) = _
        rw [hDepth, ← Nat.add_assoc, Nat.add_right_comm]
        exact hj
    have hLin := linearAnswers_of_leafAnswers L counts Q fun b =>
      let ⟨j, _, h⟩ := hLeaf b
      ⟨j, h⟩
    obtain ⟨dec, hCorrectQ, hLinearQ⟩ :=
      exists_linear_decoder Q hLin f (hForkCorrect hCorrect hCorrect₁ hCorrect₂)
    have hParentSeed : Fintype.card P.Seed = 2 ^
        (counts ℓ * L.queryCount ℓ) := by
      simpa only [LevelData.queryCount, LevelData.alphabetSize, Fintype.card_fin] using hSeed
    obtain ⟨seed⟩ := fork_seed counts ℓ left right hParentSeed hSeed₁ hSeed₂
    exact ⟨withLinearDecoder Q dec, hCorrectQ, hPrivacy, hLinearQ, hLeaf, ⟨eQ.trans seed⟩⟩

private theorem answerCount_pos (L : LevelData r) (hL : L.Valid) (ℓ : Fin r) :
    0 < L.answerCount ℓ := by
  classical
  obtain ⟨m, hm⟩ := design_terms_nonempty (L.design ℓ) (hL.2.2 ℓ).1
  let a : L.answerDictionary ℓ :=
    ⟨m.1, (hL.2.2 ℓ).2.2.1 (Finset.mem_image.mpr ⟨m, hm, rfl⟩)⟩
  let γ := (alphabet_nonempty L hL ℓ.val ℓ.isLt.le).some
  have hc : Nonempty (LevelAnswer L ℓ) := ⟨⟨a, fun _ => γ⟩⟩
  change 0 < cost (Fintype.card (LevelAlphabet L ℓ)) (L.answerDictionary ℓ)
  rw [← card_tableCoordinate]
  exact Fintype.card_pos_iff.mpr hc

private theorem componentCount_pos (L : LevelData r) (hL : L.Valid) (ℓ : Fin r) :
    0 < L.componentCount ℓ.val ℓ.isLt.le := by
  unfold LevelData.componentCount
  exact Finset.prod_pos fun j _ => answerCount_pos L hL ⟨j.val, j.isLt.trans ℓ.isLt⟩

private theorem componentCount_dvd (L : LevelData r) (a b : Fin r) (hab : a.val ≤ b.val) :
    L.componentCount a.val a.isLt.le ∣ L.componentCount b.val b.isLt.le := by
  suffices h : ∀ n, a.val ≤ n → ∀ hn : n ≤ r,
      L.componentCount a.val a.isLt.le ∣ L.componentCount n hn by
    exact h b.val hab b.isLt.le
  intro n h
  induction n, h using Nat.le_induction with
  | base =>
    intro _
    exact dvd_refl _
  | succ n _ ih =>
    intro hn
    have hc := componentCount_succ L ⟨n, hn⟩
    exact hc.symm ▸ dvd_mul_of_dvd_left (ih (Nat.le_of_succ_le hn)) _

/-- Number of components at level j in the subtree that starts with m components at level i. -/
def subtreeComponentCount (L : LevelData r) (i : Fin r) (m : ℕ) (j : Fin r) : ℕ :=
  m * (L.componentCount j.val j.isLt.le / L.componentCount i.val i.isLt.le)

private theorem subtreeComponentCount_succ (L : LevelData r) (i : Fin r) (m : ℕ)
    (j : Fin r) (hj : j.val + 1 < r) (hij : i.val ≤ j.val) :
    subtreeComponentCount L i m ⟨j.val + 1, hj⟩ =
      subtreeComponentCount L i m j * L.answerCount j := by
  unfold subtreeComponentCount
  rw [componentCount_succ L j, mul_comm (L.componentCount j.val j.isLt.le),
    Nat.mul_div_assoc _ (componentCount_dvd L i j hij)]
  ac_rfl

/-- lem:subtree-scheme. At each internal node, use the design scheme for that level and
retrieve its answers through the two child subtrees. The task starts with |I| components at
level i. At level j it has |I| times the ratio M_j / M_i components. -/
theorem lem_subtree_scheme (hDesign : Legacy.Statements.thm_design_to_pir_2)
    (hFork : Statements.prop_fork) (L : LevelData r) (hL : L.Valid) (T : ServerTree)
    (i : Fin r) (hT : T ≠ .nil) (hHeight : i.val + T.height ≤ r)
    {DB I : Type} [Finite DB] [Fintype I] (D : ℕ) (hD : 1 ≤ D) (hWidth : D ≤ L.width i)
    (ξ : DB → ProductArrays (LevelAlphabet L i) D I) :
    ∃ P : Scheme DB (ProductSelectors (LevelAlphabet L i) D I) (I → F2)
        T.numLeaves,
      P.Correct (productTask (LevelAlphabet L i) D I hD (fun κ db => ξ db κ)) ∧
      P.TPrivate (T.numLeaves - 1) ∧ P.LinearReconstructionVector ∧
      (∀ b, ∃ j : Fin r, i.val + T.leafDepth b = j.val + 1 ∧
        SubtreeLeafAnswers L (subtreeComponentCount L i (Fintype.card I) j) ξ P b j) ∧
      Nonempty (P.Seed ≃ Bits (subtreeSeedBits L (subtreeComponentCount L i (Fintype.card I)) T i.val)) := by
  classical
  let counts := subtreeComponentCount L i (Fintype.card I)
  have hStart : counts i = Fintype.card I := by
    simp only [counts, subtreeComponentCount, Nat.div_self (componentCount_pos L hL i), mul_one]
  let comp := (finCongr hStart).trans (Fintype.equivFin I).symm
  let arrays : ProductArrays (LevelAlphabet L i) D I →ₗ[F2] LevelArrays L counts i D :=
    LinearMap.pi fun κ => LinearMap.proj (comp κ)
  let τ : ProductSelectors (LevelAlphabet L i) D I → LevelTarget L counts i D :=
    fun target κ => target (comp κ)
  let project : (LevelComponents counts i → F2) →ₗ[F2] (I → F2) :=
    LinearMap.pi fun κ => LinearMap.proj (comp.symm κ)
  obtain ⟨Q, hCorrect, hPrivate, hLinear, hLeaf, hSeed⟩ :=
    build_subtree hDesign hFork L hL counts i.val (subtreeComponentCount_succ L i (Fintype.card I)) T
      i (Nat.le_refl _) hHeight hT D hD hWidth arrays
  let P := adaptScheme Q ξ τ project
  refine ⟨P, ?_, adaptScheme_tPrivate Q ξ τ project hPrivate,
    adaptScheme_linearReconstructionVector Q ξ τ project hLinear, ?_, hSeed⟩
  · have h := adaptScheme_correct Q ξ τ project hCorrect
    intro db target ω
    rw [h db target ω]
    funext κ
    simp only [project, τ, arrays, productTask, LinearMap.pi_apply, LinearMap.proj_apply,
      Equiv.apply_symm_apply]
  · intro b
    obtain ⟨j, hj, hLeaf⟩ := hLeaf b
    exact ⟨j, hj, adaptScheme_leafAnswers L id Q ξ τ project b j hLeaf⟩

/-- Apply the subtree construction at the root to a one-component task. -/
theorem tree_scheme (hDesign : Legacy.Statements.thm_design_to_pir_2)
    (hFork : Statements.prop_fork) : Statements.prop_tree_scheme := by
  classical
  intro r L hL T hT hHeight DB _ D hD hWidth ξ
  let _ := L.rootFintype
  let ℓ : Fin r := ⟨0, hL.1⟩
  let encode : DB → ProductArrays L.RootAlphabet D Unit := fun db _ => ξ db
  obtain ⟨Q, hCorrect, hPrivate, hLinear, hLeaf, hSeed⟩ :=
    lem_subtree_scheme hDesign hFork L hL T ℓ hT (by simpa only [ℓ, zero_add] using hHeight)
      D hD hWidth encode
  let project : (Unit → F2) →ₗ[F2] F2 := LinearMap.proj ()
  let τ : (Fin D → L.RootAlphabet → F2) → ProductSelectors L.RootAlphabet D Unit :=
    fun target _ => target
  let P := adaptScheme Q id τ project
  have hCounts : subtreeComponentCount L ℓ (Fintype.card Unit) =
      fun j => L.componentCount j.val j.isLt.le := by
    funext j
    simp [subtreeComponentCount, LevelData.componentCount, ℓ]
  refine ⟨P, adaptScheme_correct Q id τ project hCorrect,
    adaptScheme_tPrivate Q id τ project hPrivate, ?_, ?_, ?_⟩
  · exact linearReconstruction_of_vector P
      (adaptScheme_linearReconstructionVector Q id τ project hLinear)
  · intro b
    obtain ⟨j, hj, hLeaf⟩ := hLeaf b
    have hDesc := adaptScheme_leafAnswers L encode Q id τ project b j hLeaf
    rw [hCounts] at hDesc
    obtain ⟨hq, ha, qCoord, aCoord, arrays, hAnswer⟩ := hDesc
    let encodeArray : RootArray L D →ₗ[F2] ProductArrays L.RootAlphabet D Unit :=
      LinearMap.pi fun _ => LinearMap.id
    exact ⟨j, by simpa only [ℓ, zero_add] using hj,
      hq, ha, qCoord, aCoord, arrays.comp encodeArray, hAnswer⟩
  · rwa [hCounts, subtreeSeedBits_eq_treeSeedBits] at hSeed

end DesignPIR.Lib.TreeScheme
