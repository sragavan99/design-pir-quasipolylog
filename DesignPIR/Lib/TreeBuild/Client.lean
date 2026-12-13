import DesignPIR.Lib.TreeBuild.Scheme

/-! The index-based client operations on lists of bits, independent of all selector data. -/

namespace DesignPIR.Lib.TreeBuild

/-- Evaluate the capped squarefree monomials on a numbered target, in size/colex order. -/
noncomputable def monomialList (N e cap : ℕ) (target : List F2) : List F2 :=
  List.ofFn fun s : Fin (TreeClient.maskLength N (e * cap)) =>
    cubeMono ((TreeClient.maskCoord N e cap).symm s).val
      (fun p : Fin N => target[p.val]?.getD 0)

/-- The target and seed at each of the two children of a masked node. -/
structure ChildInputs where
  leftTarget : List F2
  rightTarget : List F2
  leftSeed : List F2
  rightSeed : List F2

/-- Split the seed in preorder and add the target monomials to the right mask. -/
noncomputable def childInputs (J jStar level : ℕ) (left : ServerTree)
    (target seed : List F2) : ChildInputs :=
  let childLevel := level + 1
  let maskBits := targetLength J jStar childLevel
  let leftSeedBits := seedLength J jStar left childLevel
  let mask := seed.take maskBits
  let rest := seed.drop maskBits
  let weights := monomialList (targetLength J jStar level) (selectorDegree jStar level)
    (lagrangeQueryCap (J - level * jStar)) target
  ⟨mask, List.zipWith (· + ·) mask weights, rest.take leftSeedBits, rest.drop leftSeedBits⟩

/-- The client query, expressed using only numbered positions and the balanced tree. -/
noncomputable def encodedQuery (J jStar : ℕ) :
    (T : ServerTree) → (level : ℕ) → (target seed : List F2) →
      Fin T.numLeaves → List F2
  | .nil, _, target, _, _ => target
  | .node _ left right, level, target, seed, b =>
    let next := childInputs J jStar level left target seed
    Fin.addCases
      (encodedQuery J jStar left (level + 1) next.leftTarget next.leftSeed)
      (encodedQuery J jStar right (level + 1) next.rightTarget next.rightSeed) b

/-- Contract the XOR of the child outputs against the target monomials. -/
noncomputable def encodedContract (J jStar level : ℕ) (target leftAnswer rightAnswer : List F2) :
    List F2 :=
  let cap := J - level * jStar
  let N := targetLength J jStar level
  let e := selectorDegree jStar level
  let weights := monomialList N e cap target
  List.ofFn fun o : Fin (outputCount J jStar level) =>
    ∑ s : Fin (TreeClient.maskLength N (e * cap)),
      let a := (finProdFinEquiv (o, s)).val
      weights[s.val]?.getD 0 * (leftAnswer[a]?.getD 0 + rightAnswer[a]?.getD 0)

/-- The client reconstruction, expressed in numbered parent-output-major order. -/
noncomputable def encodedReconstruct (J jStar : ℕ) :
    (T : ServerTree) → (level : ℕ) → (target seed : List F2) →
      (Fin T.numLeaves → List F2) → List F2
  | .nil, _, _, _, answers => answers (0 : Fin 1)
  | .node _ left right, level, target, seed, answers =>
    let next := childInputs J jStar level left target seed
    let leftAnswer := encodedReconstruct J jStar left (level + 1) next.leftTarget next.leftSeed
      (fun b => answers (Fin.castAdd right.numLeaves b))
    let rightAnswer := encodedReconstruct J jStar right (level + 1) next.rightTarget next.rightSeed
      (fun b => answers (Fin.natAdd left.numLeaves b))
    encodedContract J jStar level target leftAnswer rightAnswer

/-- A vector listed in the order of its coordinate equivalence. -/
def vectorList {X : Type} {N : ℕ} (coord : X ≃ Fin N) (values : X → F2) : List F2 :=
  List.ofFn (values ∘ coord.symm)

theorem vectorList_get {X : Type} {N : ℕ} (coord : X ≃ Fin N) (values : X → F2) (x : X) :
    (vectorList coord values)[(coord x).val]?.getD 0 = values x := by
  rw [vectorList, List.getElem?_ofFn, dite_eq_left (coord x).isLt]
  simp only [Option.getD_some, Function.comp_apply, Fin.eta, Equiv.symm_apply_apply]

theorem vectorList_cast {X : Type} {N M : ℕ} (coord : X ≃ Fin N) (h : N = M) (x : X → F2) :
    vectorList (coord.trans (finCongr h)) x = vectorList coord x := by
  subst M
  rfl

theorem vectorList_add {X : Type} {N : ℕ} (coord : X ≃ Fin N) (x y : X → F2) :
    List.zipWith (· + ·) (vectorList coord x) (vectorList coord y) =
      vectorList coord (fun p => x p + y p) := by
  apply List.ext_getElem?
  intro i
  unfold vectorList
  rw [List.getElem?_zipWith]
  simp only [List.getElem?_ofFn]
  by_cases hi : i < N <;> simp [hi]

/-- A monomial entry in packed order is the monomial of the corresponding subset. -/
theorem monomialList_get {X : Type} {N e cap : ℕ} (coord : X ≃ Fin N)
    (target : X → F2) (s : MaskCoordinate X e cap) :
    (monomialList N e cap (vectorList coord target))[(maskCoord coord e cap s).val]?.getD 0 =
      cubeMono s.val target := by
  rw [monomialList, List.getElem?_ofFn, dite_eq_left (maskCoord coord e cap s).isLt]
  simp only [maskCoord, Option.getD_some, Equiv.trans_apply, Fin.eta, Equiv.symm_apply_apply]
  change (∏ p ∈ s.val.map coord.toEmbedding,
    (vectorList coord target)[p.val]?.getD 0) = cubeMono s.val target
  rw [Finset.prod_map]
  simp only [cubeMono, Equiv.toEmbedding_apply, vectorList_get]

theorem vectorList_monomials {X : Type} {N e cap : ℕ} (coord : X ≃ Fin N) (target : X → F2) :
    vectorList (maskCoord coord e cap) (fun s => cubeMono s.val target) =
      monomialList N e cap (vectorList coord target) := by
  unfold vectorList monomialList
  congr 1
  funext i
  let s := (maskCoord coord e cap).symm i
  have hi : maskCoord coord e cap s = i := Equiv.apply_symm_apply _ _
  have h := monomialList_get coord target s
  rw [hi, monomialList, List.getElem?_ofFn, dite_eq_left i.isLt] at h
  exact h.symm

theorem seedList_append {Q : Type} {q : ℕ} (coord : Q ≃ Fin q) (m n : ℕ)
    (ω : Bits (q + (m + n))) :
    let split := splitSeed coord m n ω
    List.ofFn ω = vectorList coord split.1 ++ (List.ofFn split.2.1 ++ List.ofFn split.2.2) := by
  let split := splitSeed coord m n ω
  have h : Fin.append (split.1 ∘ coord.symm) (Fin.append split.2.1 split.2.2) = ω := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      change split.1 (coord.symm i) = ω (Fin.castAdd (m + n) i)
      rw [splitSeed_mask coord, Equiv.apply_symm_apply]
    | right i =>
      rw [Fin.append_right]
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left]; rfl
      | right i => rw [Fin.append_right]; rfl
  calc
    List.ofFn ω = List.ofFn (Fin.append (split.1 ∘ coord.symm) (Fin.append split.2.1 split.2.2)) :=
      congrArg List.ofFn h.symm
    _ = _ := by
      simp only [List.ofFn_fin_append, vectorList]
      rfl

/-- The list routine gives exactly the two node masks and the two independent seeds. -/
theorem childInputs_matches {n J jStar level j m tail : ℕ} (u : TaskAt n J jStar level j)
    (left : ServerTree) (hm : m = seedLength J jStar left (level + 1)) (x : u.X → F2)
    (ω : Bits (targetLength J jStar (level + 1) + (m + tail))) :
    let split := splitSeed u.queryCoord m tail ω
    let input := childInputs J jStar level left (vectorList u.targetCoord x) (List.ofFn ω)
    input.leftTarget = vectorList u.queryCoord split.1 ∧
    input.rightTarget = vectorList u.queryCoord (Branch.rightQuery split.1 x) ∧
    input.leftSeed = List.ofFn split.2.1 ∧ input.rightSeed = List.ofFn split.2.2 := by
  let split := splitSeed u.queryCoord m tail ω
  let mask := vectorList u.queryCoord split.1
  let ls := List.ofFn split.2.1
  let rs := List.ofFn split.2.2
  have hseed : List.ofFn ω = mask ++ (ls ++ rs) := seedList_append u.queryCoord _ _ _
  have hmask : mask.length = targetLength J jStar (level + 1) := List.length_ofFn
  have hleft : ls.length = seedLength J jStar left (level + 1) := List.length_ofFn.trans hm
  have hw : monomialList (targetLength J jStar level) (selectorDegree jStar level)
      (lagrangeQueryCap (J - level * jStar)) (vectorList u.targetCoord x) =
        vectorList u.queryCoord (fun s => cubeMono s.val x) := by
    rw [TaskAt.queryCoord, vectorList_cast, ← u.stage_eq]
    exact (vectorList_monomials u.targetCoord x).symm
  dsimp only [childInputs]
  rw [hseed, List.take_left' hmask, List.drop_left' hmask, List.take_left' hleft, List.drop_left' hleft,
    hw, vectorList_add]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- On a full coordinate array, the list of monomials can be evaluated by array index. -/
theorem monomialList_ofFn {N e cap : ℕ} (target : Bits N) :
    monomialList N e cap (List.ofFn target) =
      List.ofFn (fun s : Fin (TreeClient.maskLength N (e * cap)) =>
        cubeMono ((TreeClient.maskCoord N e cap).symm s).val target) := by
  unfold monomialList
  congr 1
  funext s
  apply congrArg (cubeMono ((TreeClient.maskCoord N e cap).symm s).val)
  funext i
  rw [List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

/-- The split and addition on full coordinate arrays implement the two target/seed lists. -/
theorem childInputs_ofFn (J jStar level : ℕ) (left right : ServerTree)
    (target : Bits (targetLength J jStar level))
    (ω : Bits (seedLength J jStar (.node () left right) level)) :
    let N := targetLength J jStar level
    let j := J - level * jStar
    let e := selectorDegree jStar level
    let q := targetLength J jStar (level + 1)
    let maskAndSeeds := splitSeed (Equiv.refl (Fin q))
      (seedLength J jStar left (level + 1)) (seedLength J jStar right (level + 1)) ω
    let inputs := childInputs J jStar level left (List.ofFn target) (List.ofFn ω)
    let rightTarget : Bits q :=
      fun i => maskAndSeeds.1 i +
        cubeMono ((TreeClient.maskCoord N e (lagrangeQueryCap j)).symm i).val target
    inputs.leftTarget = List.ofFn maskAndSeeds.1 ∧
    inputs.rightTarget = List.ofFn rightTarget ∧
    inputs.leftSeed = List.ofFn maskAndSeeds.2.1 ∧
    inputs.rightSeed = List.ofFn maskAndSeeds.2.2 := by
  let q := targetLength J jStar (level + 1)
  let m := seedLength J jStar left (level + 1)
  let tail := seedLength J jStar right (level + 1)
  let split := splitSeed (Equiv.refl (Fin q)) m tail ω
  let mask := List.ofFn split.1
  let ls := List.ofFn split.2.1
  let rs := List.ofFn split.2.2
  have hseed : List.ofFn ω = mask ++ (ls ++ rs) :=
    seedList_append (Equiv.refl (Fin q)) m tail ω
  have hmask : mask.length = q := List.length_ofFn
  have hleft : ls.length = m := List.length_ofFn
  have hZip (a b : Bits q) : List.zipWith (· + ·) (List.ofFn a) (List.ofFn b) =
      List.ofFn (fun k => a k + b k) :=
    vectorList_add (Equiv.refl (Fin q)) a b
  dsimp only [childInputs]
  rw [hseed, List.take_left' hmask, List.drop_left' hmask, List.take_left' hleft, List.drop_left' hleft,
    monomialList_ofFn]
  exact ⟨rfl, hZip split.1 _, rfl, rfl⟩

/-- The output at each numbered coordinate is the corresponding row of the weighted XOR. -/
theorem encodedContract_ofFn (J jStar level : ℕ) (target : Bits (targetLength J jStar level))
    (leftAnswer rightAnswer : Bits (outputCount J jStar (level + 1))) :
    let N := targetLength J jStar level
    let j := J - level * jStar
    let e := selectorDegree jStar level
    encodedContract J jStar level (List.ofFn target) (List.ofFn leftAnswer) (List.ofFn rightAnswer) =
      List.ofFn fun o : Fin (outputCount J jStar level) =>
        ∑ s : Fin (TreeClient.maskLength N (e * j)),
          let a : Fin (outputCount J jStar (level + 1)) := finProdFinEquiv (o, s)
          cubeMono ((TreeClient.maskCoord N e j).symm s).val target *
            (leftAnswer a + rightAnswer a) := by
  dsimp only [encodedContract]
  rw [monomialList_ofFn]
  congr 1
  funext o
  apply Finset.sum_congr rfl
  intro s _
  have ha : (finProdFinEquiv (o, s)).val < outputCount J jStar (level + 1) :=
    (finProdFinEquiv (o, s)).isLt
  rw [List.getElem?_ofFn, dite_eq_left s.isLt, List.getElem?_ofFn, dite_eq_left ha,
    List.getElem?_ofFn, dite_eq_left ha]
  rfl

end DesignPIR.Lib.TreeBuild
