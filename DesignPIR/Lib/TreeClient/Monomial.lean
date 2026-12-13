import DesignPIR.Lib.TreeClient.ColexOrder

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM Finset

/-- A bit vector held in one word per coordinate. -/
def BitsAt {N : ℕ} (base : ℕ) (mem : ℕ → ℕ) (x : Bits N) : Prop :=
  ∀ i : Fin N, mem (base + i.val) = (x i).val

theorem bit_val_mul : ∀ x y : F2, (x * y).val = x.val * y.val := by decide

theorem bit_val_add : ∀ x y : F2, (x + y).val = x.val ^^^ y.val := by decide

private noncomputable def productPrefix {N : ℕ} (S : Finset (Fin N)) (x : Bits N) (i : ℕ) : F2 :=
  ∏ j ∈ range i, if h : j < S.card then x (S.orderEmbOfFin rfl ⟨j, h⟩) else 1

private theorem productPrefix_card {N : ℕ} (S : Finset (Fin N)) (x : Bits N) :
    productPrefix S x S.card = cubeMono S x := by
  unfold productPrefix cubeMono
  refine Finset.prod_bij (fun i hi => S.orderEmbOfFin rfl ⟨i, mem_range.mp hi⟩)
    (fun _ _ => Finset.orderEmbOfFin_mem _ _ _) ?_ ?_ ?_
  · intro i _ j _ he
    exact congrArg Fin.val ((S.orderEmbOfFin rfl).injective he)
  · intro x hx
    let i := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
    refine ⟨i.val, mem_range.mpr i.isLt, ?_⟩
    rw [← coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
  · intro i hi
    simp [mem_range.mp hi]

private def monomialBody : Code Basis.standard 8 :=
  .seq (.op (.bin .add 6 0 4)) <|
    .seq (.op (.load 7 6)) <|
    .seq (.op (.bin .add 6 2 7)) <|
    .seq (.op (.load 7 6)) <|
    .seq (.op (.bin .mul 3 3 7)) <|
    .op (.bin .add 4 4 5)

/-- Evaluate a monomial on an unpacked target. Register 0 is the array base, 1 the set size,
2 the target base and 3 the result. -/
def monomialCode : Code Basis.standard 8 :=
  .seq (.op (.const 3 1)) <|
    .seq (.op (.const 4 0)) <|
    .seq (.op (.const 5 1)) <|
    .loop (.lt 4 1) monomialBody

private def MonomialInvariant {N : ℕ} (S : Finset (Fin N)) (target : Bits N) (x : Data 8)
    (i : ℕ) (y : Data 8) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = S.card ∧ y.regs 2 = x.regs 2 ∧
  y.regs 3 = (productPrefix S target i).val ∧ y.regs 4 = i ∧ y.regs 5 = 1 ∧ y.mem = x.mem

private theorem monomialLoop_execWithin {N w : ℕ} (S : Finset (Fin N)) (target : Bits N)
    (x : Data 8)
    (hOne : Fits w 1) (ha : Fits w (x.regs 0 + S.card)) (ht : Fits w (x.regs 2 + N))
    (hArray : ∀ i < S.card, x.mem (x.regs 0 + i) = sortedMaskArray S i)
    (hTarget : BitsAt (x.regs 2) x.mem target)
    {z : Data 8} (hStart : MonomialInvariant S target x 0 z) :
    ∃ y, ExecWithin w (.loop (.lt 4 1) monomialBody) z y (8 * S.card + 2) ∧
      MonomialInvariant S target x S.card y := by
  have h4 := hStart.2.2.2.2.1
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := monomialBody) (index := 4) (limit := 1)
    (T := 6) (MonomialInvariant S target x) (fun _ h => h.2.1) (by
      intro u hu hi
      rcases hu with ⟨hB, hS, hT, hProd, _, hInc, hm⟩
      let i := u.regs 4
      have hi' : i < S.card := hi
      let coord := S.orderEmbOfFin rfl ⟨i, hi'⟩
      have hArray' : x.mem (x.regs 0 + i) = coord.val := by
        rw [hArray i hi']
        simp [coord, sortedMaskArray, hi']
      have hTarget' : x.mem (x.regs 2 + coord.val) = (target coord).val := hTarget coord
      have ha' : Fits w (x.regs 0 + i) := ha.of_le (by omega)
      have ht' : Fits w (x.regs 2 + coord.val) := ht.of_le (by have := coord.isLt; omega)
      have hiFit : Fits w (i + 1) := ha.of_le (by omega)
      have hStep : productPrefix S target (i + 1) = productPrefix S target i * target coord := by
        unfold productPrefix
        rw [Finset.prod_range_succ]
        simp [hi', coord]
      have hProductFit : Fits w ((productPrefix S target i).val * (target coord).val) := by
        rw [← bit_val_mul]
        exact hOne.of_le (by have := ZMod.val_lt (productPrefix S target i * target coord); omega)
      dsimp only [i] at hArray' ha' hiFit hStep hProductFit
      apply WP.exists_execWithin
      unfold monomialBody
      wram_exec [hB, hS, hT, hProd, hInc, hm, hArray', hTarget', ha', ht', hiFit, hProductFit]
      wram_simp [MonomialInvariant, hB, hS, hT, hInc, hm, hArray', hTarget', hStep, bit_val_mul]) (by omega) (h4.symm ▸ hStart)
  exact ⟨y, by simpa [h4, Nat.mul_comm] using he, hy⟩

theorem monomialCode_execWithin {N w : ℕ} (S : Finset (Fin N)) (target : Bits N)
    (x : Data 8) (hOne : Fits w 1) (ha : Fits w (x.regs 0 + S.card))
    (ht : Fits w (x.regs 2 + N)) (hSize : x.regs 1 = S.card)
    (hArray : ∀ i < S.card, x.mem (x.regs 0 + i) = sortedMaskArray S i)
    (hTarget : BitsAt (x.regs 2) x.mem target) :
    ∃ y, ExecWithin w monomialCode x y (8 * S.card + 5) ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = (cubeMono S target).val ∧
      y.mem = x.mem := by
  apply WP.exists_execWithin
  unfold monomialCode
  wram_exec [hOne]
  apply WP.name
  intro z hz
  have hStart : MonomialInvariant S target x 0 z := by
    subst z
    wram_simp [MonomialInvariant, hSize, productPrefix]
    rfl
  obtain ⟨y, he, h0, h1, h2, h3, _, _, hm⟩ := monomialLoop_execWithin S target x hOne ha ht hArray hTarget hStart
  refine WP.of_execWithin he ⟨by omega, h0, h1.trans hSize.symm, h2, ?_, hm⟩
  rwa [productPrefix_card] at h3

end DesignPIR.Lib.TreeClient
