import DesignPIR.Lib.PrivateProduct.Uniform

/-!
The product branching program has a chain with one edge per sender after
its first edge. A shortcut from its start to its end contributes the
common additive bit. We randomize the lower block by an invertible matrix
on the right, and mask all but the last entry of the normalized first row.
The row and lower block are encoded using all their entries.
-/

namespace DesignPIR.Lib.PrivateProduct

open Finset Matrix

private abbrev Vertex (p : ℕ) := Fin (p + 1)
private abbrev Row (p : ℕ) := Vertex p → F2
private abbrev Lower (p : ℕ) := Matrix (Vertex p) (Vertex p) F2
private abbrev Block (p : ℕ) := Row p × Lower p
private abbrev Position (p : ℕ) := Vertex p ⊕ (Vertex p × Vertex p)

private def row (p : ℕ) (α μ : F2) : Row p :=
  Pi.single 0 α + Pi.single (Fin.last p) μ

private def edge {p : ℕ} (j : Fin p) (b : F2) : Lower p :=
  Matrix.single j.castSucc j.succ b

private def lower {p : ℕ} (x : Bits p) : Lower p :=
  1 + ∑ j, edge j (x j)

private theorem lower_isUnit {p : ℕ} (x : Bits p) : IsUnit (lower x) := by
  have hdiag (i : Vertex p) : lower x i i = 1 := by
    rw [lower, Matrix.add_apply, Matrix.one_apply, ite_eq_left rfl, Matrix.sum_apply]
    have hz (j : Fin p) : ¬(j.castSucc = i ∧ j.succ = i) := by
      rintro ⟨h₁, h₂⟩
      exact Fin.castSucc_lt_succ.ne (h₁.trans h₂.symm)
    simp [edge, hz]
  have htri : (lower x).IsUpperTriangular := by
    intro i k h
    change k < i at h
    rw [lower, Matrix.add_apply, Matrix.one_apply, ite_eq_right h.ne', Matrix.sum_apply]
    have hz (j : Fin p) : ¬(j.castSucc = i ∧ j.succ = k) := by
      rintro ⟨h₁, h₂⟩
      exact h.not_gt (h₁ ▸ h₂ ▸ Fin.castSucc_lt_succ)
    simp [edge, hz]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

private def suffix {p : ℕ} (x : Bits p) (i : Vertex p) : F2 :=
  ∏ j ∈ univ.filter (fun j : Fin p => i.val ≤ j.val), x j

private theorem suffix_last {p : ℕ} (x : Bits p) : suffix x (Fin.last p) = 1 := by
  simp [suffix, Fin.last, Nat.not_le_of_lt, Fin.is_lt]

private theorem suffix_zero {p : ℕ} (x : Bits p) : suffix x 0 = ∏ j, x j := by
  simp [suffix]

private theorem suffix_castSucc {p : ℕ} (x : Bits p) (j : Fin p) :
    suffix x j.castSucc = x j * suffix x j.succ := by
  have hi : univ.filter (fun k : Fin p => j.castSucc.val ≤ k.val) =
      insert j (univ.filter (fun k : Fin p => j.succ.val ≤ k.val)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.val_castSucc, Fin.val_succ]
    constructor
    · intro hk
      by_cases h : k = j
      · exact Or.inl h
      · have hn : k.val ≠ j.val := fun he => h (Fin.ext he)
        exact Or.inr (by omega)
    · rintro (rfl | hk) <;> omega
  unfold suffix
  rw [hi, Finset.prod_insert (by simp)]

private theorem lower_mulVec_suffix {p : ℕ} (x : Bits p) :
    lower x *ᵥ suffix x = Pi.single (Fin.last p) 1 := by
  rw [lower, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  funext i
  simp only [Pi.add_apply, Finset.sum_apply]
  induction i using Fin.lastCases with
  | last =>
      simp [edge, Matrix.single_mulVec, Fin.castSucc_ne_last, Ne.symm, suffix_last]
  | cast j =>
      have hsum : (∑ k : Fin p, (edge k (x k) *ᵥ suffix x) j.castSucc) =
          x j * suffix x j.succ := by
        simp [edge, Matrix.single_mulVec, Function.update_apply, Fin.castSucc_inj]
      rw [hsum, suffix_castSucc, ZModModule.add_self]
      simp [Fin.castSucc_ne_last]

private noncomputable def normRow {p : ℕ} (b : Block p) : Row p :=
  b.1 ᵥ* b.2⁻¹

private theorem normRow_last {p : ℕ} (x : Bits p) (α μ : F2) :
    normRow (row p α μ, lower x) (Fin.last p) = PrivateProductProtocol.output x α μ := by
  let C := lower x
  have hC : IsUnit C := lower_isUnit x
  let _ := hC.invertible
  have hs : C⁻¹ *ᵥ (Pi.single (Fin.last p) 1 : Row p) = suffix x :=
    Matrix.inv_mulVec_eq_vec (lower_mulVec_suffix x).symm
  have hs' : ∀ i, C⁻¹ i (Fin.last p) = suffix x i := by
    intro i
    have hi := congrFun hs i
    simpa [Matrix.mulVec_single, Matrix.col] using hi
  unfold normRow PrivateProductProtocol.output
  change (row p α μ ᵥ* C⁻¹) (Fin.last p) = _
  simp [Matrix.vecMul, dotProduct, row, Pi.add_apply, Pi.single_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, hs', suffix_zero, suffix_last, add_comm]

private def blockShare {p : ℕ} [NeZero p] (j : Fin p) (b α μ : F2) : Block p :=
  (if j = 0 then row p α μ else 0, (if j = 0 then 1 else 0) + edge j b)

private theorem sum_blockShare {p : ℕ} [NeZero p] (x : Bits p) (α μ : F2) :
    (∑ j, blockShare j (x j) α μ) = (row p α μ, lower x) := by
  apply Prod.ext
  · change AddMonoidHom.fst _ _ (∑ j, blockShare j (x j) α μ) = _
    rw [map_sum]
    simp [blockShare, AddMonoidHom.fst]
  · change AddMonoidHom.snd _ _ (∑ j, blockShare j (x j) α μ) = _
    rw [map_sum]
    simp [blockShare, AddMonoidHom.snd, lower, Finset.sum_add_distrib]

private abbrev BaseSeed (p : ℕ) := (Lower p)ˣ × Bits p
private abbrev Seed (p : ℕ) := BaseSeed p × zeroSum (Fin p) (Block p)

private def randomize {p : ℕ} (s : BaseSeed p) : Block p →+ Block p where
  toFun b := ((b.1 + Fin.snoc s.2 0 ᵥ* b.2) ᵥ* s.1.val, b.2 * ↑s.1)
  map_zero' := by simp
  map_add' b c := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.vecMul_add, Matrix.add_vecMul]
      abel
    · simp only [Prod.snd_add, add_mul]

private theorem randomize_eq {p : ℕ} (s : BaseSeed p) (u : Row p) (C : (Lower p)ˣ) :
    randomize s (u, ↑C) =
      ((normRow (u, ↑C) + Fin.snoc s.2 0) ᵥ* (C * s.1).val, (C * s.1).val) := by
  apply Prod.ext
  · change (u + Fin.snoc s.2 0 ᵥ* ↑C) ᵥ* s.1.val =
        ((u ᵥ* (↑C : Lower p)⁻¹) + Fin.snoc s.2 0) ᵥ* (C.val * s.1.val)
    conv_rhs =>
      rw [← Matrix.vecMul_vecMul, Matrix.add_vecMul, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ (Matrix.isUnits_det_units C), Matrix.vecMul_one]
  · rfl

private theorem normRow_randomize_last {p : ℕ} (s : BaseSeed p) (u : Row p)
    (C : (Lower p)ˣ) :
    normRow (randomize s (u, ↑C)) (Fin.last p) = normRow (u, ↑C) (Fin.last p) := by
  rw [randomize_eq]
  unfold normRow
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units (C * s.1)),
    Matrix.vecMul_one, Pi.add_apply, Fin.snoc_last, add_zero]

private noncomputable def baseEquiv {p : ℕ} (u v : Row p) (C D : (Lower p)ˣ) :
    BaseSeed p ≃ BaseSeed p :=
  Equiv.prodCongr (Equiv.mulLeft (D⁻¹ * C))
    (Equiv.addRight (Fin.init (normRow (u, ↑C) - normRow (v, ↑D))))

private theorem randomize_baseEquiv {p : ℕ} (u v : Row p) (C D : (Lower p)ˣ)
    (h : normRow (u, ↑C) (Fin.last p) = normRow (v, ↑D) (Fin.last p))
    (s : BaseSeed p) :
    randomize (baseEquiv u v C D s) (v, ↑D) = randomize s (u, ↑C) := by
  rw [randomize_eq, randomize_eq]
  have hC : D * (baseEquiv u v C D s).1 = C * s.1 := by
    simp [baseEquiv, mul_assoc]
  have hrow : Fin.snoc (baseEquiv u v C D s).2 0 =
      Fin.snoc s.2 0 + (normRow (u, ↑C) - normRow (v, ↑D)) := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [h]
    | cast j => simp [baseEquiv, Fin.init]
  rw [hC, hrow]
  congr 2
  abel

private def messages {p : ℕ} [NeZero p] (x : Bits p) (α μ : F2) (s : BaseSeed p)
    (j : Fin p) : Block p :=
  randomize s (blockShare j (x j) α μ)

private theorem sum_messages {p : ℕ} [NeZero p] (x : Bits p) (α μ : F2) (s : BaseSeed p) :
    (∑ j, messages x α μ s j) = randomize s (row p α μ, lower x) := by
  simp only [messages, ← map_sum, sum_blockShare]

private def blockEquiv (p : ℕ) : Block p ≃ (Position p → F2) where
  toFun b := Sum.elim b.1 (fun ij => b.2 ij.1 ij.2)
  invFun f := (f ∘ Sum.inl, Matrix.of fun i j => f (Sum.inr (i, j)))
  left_inv _ := rfl
  right_inv _ := funext fun
    | Sum.inl _ => rfl
    | Sum.inr _ => rfl

private noncomputable def blockBits (p : ℕ) : Block p ≃ Bits (Fintype.card (Position p)) :=
  (blockEquiv p).trans (Equiv.arrowCongr (Fintype.equivFin _) (Equiv.refl _))

private noncomputable def branchingProtocol (p : ℕ) (hp : 1 ≤ p) : PrivateProductProtocol p :=
  letI : NeZero p := ⟨by omega⟩
  { parties_pos := hp
    Seed := Seed p
    len := fun _ => Fintype.card (Position p)
    send := fun j b α μ ρ =>
      blockBits p (randomize ρ.1 (blockShare j b α μ) + ρ.2.1 j)
    referee := fun m => normRow (∑ j, (blockBits p).symm (m j)) (Fin.last p) }

private theorem branchingProtocol_correct (p : ℕ) (hp : 1 ≤ p) :
    (branchingProtocol p hp).Correct := by
  let _ : NeZero p := ⟨by omega⟩
  intro x α μ (ρ : Seed p)
  change normRow (∑ j, (blockBits p).symm
    (blockBits p (messages x α μ ρ.1 j + ρ.2.1 j))) (Fin.last p) = _
  have hz : (∑ j, (ρ.2 : Fin p → Block p) j) = 0 := ρ.2.2
  simp only [Equiv.symm_apply_apply, Finset.sum_add_distrib, hz, add_zero, sum_messages]
  obtain ⟨C, hC⟩ := lower_isUnit x
  rw [← hC, normRow_randomize_last, hC, normRow_last]

private theorem branchingProtocol_private (p : ℕ) (hp : 1 ≤ p) :
    (branchingProtocol p hp).Private := by
  let _ : NeZero p := ⟨by omega⟩
  let P := branchingProtocol p hp
  refine ⟨fun ω => P.transcript 0 0 ω, ?_⟩
  intro x α μ m
  let ω := PrivateProductProtocol.output x α μ
  obtain ⟨C, hC⟩ := lower_isUnit x
  obtain ⟨D, hD⟩ := lower_isUnit (0 : Bits p)
  have hnorm : normRow (row p α μ, ↑C) (Fin.last p) =
      normRow (row p 0 ω, ↑D) (Fin.last p) := by
    rw [hC, hD, normRow_last, normRow_last]
    simp [PrivateProductProtocol.output, ω]
  let e := baseEquiv (row p α μ) (row p 0 ω) C D
  have hsum (s : BaseSeed p) : (∑ j, messages x α μ s j) = ∑ j, messages 0 0 ω (e s) j := by
    rw [sum_messages, sum_messages, ← hC, ← hD]
    exact (randomize_baseEquiv (row p α μ) (row p 0 ω) C D hnorm s).symm
  let ePad := Equiv.prodCongrRight fun s =>
    compensate (messages x α μ s) (messages 0 0 ω (e s)) (hsum s)
  let eSeed : Seed p ≃ Seed p := ePad.trans (Equiv.prodCongr e (Equiv.refl _))
  apply uniformFiberProb_eq_of_equiv eSeed
  intro ρ
  funext j
  change blockBits p (messages x α μ ρ.1 j + ρ.2.1 j) =
    blockBits p (messages 0 0 ω (e ρ.1) j +
      (compensate (messages x α μ ρ.1) (messages 0 0 ω (e ρ.1)) (hsum ρ.1) ρ.2).1 j)
  rw [compensate_apply]

private theorem branchingProtocol_comm (p : ℕ) (hp : 1 ≤ p) :
    (branchingProtocol p hp).comm ≤ 6 * p ^ 3 := by
  change (∑ _ : Fin p, Fintype.card (Position p)) ≤ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_sum, Fintype.card_prod]
  have h₁ : p + 1 ≤ 2 * p := by omega
  have h₂ : p + 1 + 1 ≤ 3 * p := by omega
  calc
    _ = p * ((p + 1) * (p + 1 + 1)) := by ring
    _ ≤ p * ((2 * p) * (3 * p)) :=
      Nat.mul_le_mul_left p (Nat.mul_le_mul h₁ h₂)
    _ = _ := by ring

/-- The masked branching program gives a private product with at most `6p³` bits. -/
theorem exists_branching_protocol (p : ℕ) (hp : 1 ≤ p) :
    ∃ P : PrivateProductProtocol p, P.Correct ∧ P.Private ∧ P.comm ≤ 6 * p ^ 3 :=
  ⟨branchingProtocol p hp, branchingProtocol_correct p hp, branchingProtocol_private p hp,
    branchingProtocol_comm p hp⟩

end DesignPIR.Lib.PrivateProduct
