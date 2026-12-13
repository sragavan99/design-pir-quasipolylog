import DesignPIR.Lib.TreeClient.Combine

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM Finset

/-- Sum the coordinate products of the weights and the XOR of two answer rows. -/
def dotXor {A : ℕ} (weights left right : Bits A) : F2 :=
  ∑ i, weights i * (left i + right i)

private def dotPrefix {A : ℕ} (weights left right : Bits A) (n : ℕ) : F2 :=
  ∑ j ∈ range n, if h : j < A then weights ⟨j, h⟩ * (left ⟨j, h⟩ + right ⟨j, h⟩) else 0

private theorem dotPrefix_full {A : ℕ} (weights left right : Bits A) :
    dotPrefix weights left right A = dotXor weights left right := by
  unfold dotPrefix dotXor
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp [i.isLt]

private def dotBody : Code Basis.standard 11 :=
  .seq (.op (.bin .add 7 0 5)) <|
    .seq (.op (.load 8 7)) <|
    .seq (.op (.bin .add 7 1 5)) <|
    .seq (.op (.load 9 7)) <|
    .seq (.op (.bin .add 7 2 5)) <|
    .seq (.op (.load 10 7)) <|
    .seq (.op (.bin .xor 9 9 10)) <|
    .seq (.op (.bin .mul 8 8 9)) <|
    .seq (.op (.bin .xor 4 4 8)) <|
    .op (.bin .add 5 5 6)

/-- Contract one output row. Registers 0, 1 and 2 hold the weight and input row bases,
register 3 holds the number of columns, and register 4 receives the result bit. -/
def dotXorCode : Code Basis.standard 11 :=
  .seq (.op (.const 4 0)) <|
    .seq (.op (.const 5 0)) <|
    .seq (.op (.const 6 1)) <|
    .loop (.lt 5 3) dotBody

private def DotInvariant {A : ℕ} (weights left right : Bits A) (x : Data 11) (i : ℕ) (y : Data 11) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = A ∧
  y.regs 4 = (dotPrefix weights left right i).val ∧ y.regs 5 = i ∧ y.regs 6 = 1 ∧ y.mem = x.mem

theorem dotXorCode_execWithin {W A : ℕ} (weights left right : Bits A) (x : Data 11) (hW : 0 < W)
    (hLen : x.regs 3 = A)
    (hFitW : Fits W (x.regs 0 + A)) (hFitL : Fits W (x.regs 1 + A)) (hFitR : Fits W (x.regs 2 + A))
    (hWeights : BitsAt (x.regs 0) x.mem weights) (hLeft : BitsAt (x.regs 1) x.mem left)
    (hRight : BitsAt (x.regs 2) x.mem right) :
    ∃ y, ExecWithin W dotXorCode x y (12 * A + 5) ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = A ∧
      y.regs 4 = (dotXor weights left right).val ∧ y.mem = x.mem := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hFitBit (a : F2) : Fits W a.val := hOne.of_le (Nat.le_of_lt_succ (ZMod.val_lt a))
  apply WP.exists_execWithin
  unfold dotXorCode
  wram_exec [hOne]
  apply WP.name
  intro z hz
  have hZero : z.regs 5 = 0 := by subst z; wram_simp
  have hInit : DotInvariant weights left right x (z.regs 5) z := by
    subst z
    wram_simp [DotInvariant, hLen, dotPrefix]
    simp
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := dotBody) (index := 5) (limit := 3)
    (T := 10) (DotInvariant weights left right x) (fun _ h => h.2.2.2.1) (by
      intro s hS hs
      obtain ⟨h0, h1, h2, h3, h4, _, h6, hMem⟩ := hS
      let i : Fin A := ⟨s.regs 5, hs⟩
      have hw : x.mem (x.regs 0 + s.regs 5) = (weights i).val := hWeights i
      have hl : x.mem (x.regs 1 + s.regs 5) = (left i).val := hLeft i
      have hr : x.mem (x.regs 2 + s.regs 5) = (right i).val := hRight i
      have haw : Fits W (x.regs 0 + s.regs 5) := hFitW.of_le (by omega)
      have hal : Fits W (x.regs 1 + s.regs 5) := hFitL.of_le (by omega)
      have har : Fits W (x.regs 2 + s.regs 5) := hFitR.of_le (by omega)
      have hInc : Fits W (s.regs 5 + 1) := hFitW.of_le (by omega)
      have hLR : Fits W ((left i).val ^^^ (right i).val) := by
        rw [← bit_val_add]
        exact hFitBit _
      have hTerm : Fits W ((weights i).val * ((left i).val ^^^ (right i).val)) := by
        rw [← bit_val_add, ← bit_val_mul]
        exact hFitBit _
      have hSum : Fits W ((dotPrefix weights left right (s.regs 5)).val ^^^
          ((weights i).val * ((left i).val ^^^ (right i).val))) := by
        rw [← bit_val_add, ← bit_val_mul, ← bit_val_add]
        exact hFitBit _
      have hStep : dotPrefix weights left right (s.regs 5 + 1) =
          dotPrefix weights left right (s.regs 5) + weights i * (left i + right i) := by
        unfold dotPrefix
        rw [sum_range_succ, dite_eq_left hs]
      apply WP.exists_execWithin
      unfold dotBody
      wram_exec [h0, h1, h2, h4, h6, hMem, hw, hl, hr, haw, hal, har, hInc, hLR, hTerm, hSum]
      wram_simp [DotInvariant, h0, h1, h2, h3, h6, hMem, hStep, bit_val_mul, bit_val_add]) (by omega) hInit
  obtain ⟨h0, h1, h2, h3, h4, _, _, hm⟩ := hy
  rw [dotPrefix_full] at h4
  exact WP.of_execWithin he ⟨by simp [hZero, Nat.mul_comm], h0, h1, h2, h3, h4, hm⟩

/-- A numbered row of the parent-output-major answer layout. -/
def answerRow {R A : ℕ} (answer : Bits (R * A)) (o : Fin R) : Bits A :=
  fun i => answer (finProdFinEquiv (o, i))

/-- Contract two flattened child vectors into the parent's output vector. -/
def contractAnswers {R A : ℕ} (weights : Bits A) (left right : Bits (R * A)) : Bits R :=
  fun o => dotXor weights (answerRow left o) (answerRow right o)

private def rowDotBank : Fin 11 → Fin 18 := ![0, 8, 9, 3, 11, 12, 13, 14, 15, 16, 17]
private theorem rowDotBank_injective : rowDotBank.Injective := by decide

private def rowPrepareCode : Code Basis.standard 18 :=
  .seq (.op (.bin .mul 10 6 3)) <|
    .seq (.op (.bin .add 8 1 10)) <|
    .op (.bin .add 9 2 10)

private def rowStoreCode : Code Basis.standard 18 :=
  .seq (.op (.bin .add 10 5 6)) <|
    .seq (.op (.store 10 11)) <|
    .op (.bin .add 6 6 7)

private def contractBody : Code Basis.standard 18 :=
  .seq rowPrepareCode <|
    .seq (dotXorCode.rename rowDotBank) rowStoreCode

/-- Contract every output row. Registers 0, 1, 2 hold the weights and child answer bases,
3 is the number of weights, 4 the number of outputs, and 5 the destination base. -/
def contractAnswersCode : Code Basis.standard 18 :=
  .seq (.op (.const 6 0)) <|
    .seq (.op (.const 7 1)) <|
    .loop (.lt 6 4) contractBody

private theorem rowPrepareCode_execWithin {W : ℕ} (x : Data 18)
    (hL : Fits W (x.regs 1 + x.regs 6 * x.regs 3))
    (hR : Fits W (x.regs 2 + x.regs 6 * x.regs 3)) :
    ∃ y, ExecWithin W rowPrepareCode x y 3 ∧ y.regs 8 = x.regs 1 + x.regs 6 * x.regs 3 ∧
      y.regs 9 = x.regs 2 + x.regs 6 * x.regs 3 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 8 → i ≠ 9 → i ≠ 10 → y.regs i = x.regs i := by
  have hOff : Fits W (x.regs 6 * x.regs 3) := hL.of_le (Nat.le_add_left ..)
  apply WP.exists_execWithin
  unfold rowPrepareCode
  wram_exec [hOff, hL, hR]
  wram_simp
  intro i h8 h9 h10
  wram_simp [h8, h9, h10]

private def ContractInvariant {R A : ℕ} (weights : Bits A) (left right : Bits (R * A)) (x : Data 18)
    (i : ℕ) (y : Data 18) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = A ∧
  y.regs 4 = R ∧ y.regs 5 = x.regs 5 ∧ y.regs 6 = i ∧ y.regs 7 = 1 ∧
  (∀ j : Fin R, j.val < i → y.mem (x.regs 5 + j.val) = (contractAnswers weights left right j).val) ∧
  (∀ addr, Outside (x.regs 5) i addr → y.mem addr = x.mem addr)

theorem contractAnswersCode_execWithin {W R A : ℕ} (weights : Bits A) (left right : Bits (R * A))
    (x : Data 18) (hW : 0 < W) (hCols : x.regs 3 = A) (hRows : x.regs 4 = R)
    (hFit : Fits W (x.regs 5 + R))
    (hSepW : x.regs 0 + A ≤ x.regs 5) (hSepL : x.regs 1 + R * A ≤ x.regs 5)
    (hSepR : x.regs 2 + R * A ≤ x.regs 5)
    (hWeights : BitsAt (x.regs 0) x.mem weights) (hLeft : BitsAt (x.regs 1) x.mem left)
    (hRight : BitsAt (x.regs 2) x.mem right) :
    ∃ y, ExecWithin W contractAnswersCode x y ((12 * A + 13) * R + 4) ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = A ∧ y.regs 4 = R ∧
      y.regs 5 = x.regs 5 ∧ BitsAt (x.regs 5) y.mem (contractAnswers weights left right) ∧
      ∀ addr, Outside (x.regs 5) R addr → y.mem addr = x.mem addr := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  apply WP.exists_execWithin
  unfold contractAnswersCode
  wram_exec [hOne]
  apply WP.name
  intro z hz
  have hZero : z.regs 6 = 0 := by subst z; wram_simp
  have hInit : ContractInvariant weights left right x (z.regs 6) z := by
    subst z
    wram_simp [ContractInvariant, hCols, hRows]
    exact ⟨fun _ h => h.elim, fun _ _ => trivial⟩
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := contractBody) (index := 6) (limit := 4)
    (T := 12 * A + 11) (ContractInvariant weights left right x) (fun _ h => h.2.2.2.2.1) (by
      intro s hS hi
      obtain ⟨h0, h1, h2, h3, h4, h5, _, h7, hPrefix, hFrame⟩ := hS
      let o : Fin R := ⟨s.regs 6, hi⟩
      have hOff : s.regs 6 * A + A ≤ R * A := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
      have hFitL : Fits W (s.regs 1 + s.regs 6 * s.regs 3) := hFit.of_le (by rw [h1, h3]; omega)
      have hFitR : Fits W (s.regs 2 + s.regs 6 * s.regs 3) := hFit.of_le (by rw [h2, h3]; omega)
      obtain ⟨u, hu, hu8, hu9, huMem, huFrame⟩ := rowPrepareCode_execWithin s hFitL hFitR
      rw [h1, h3] at hu8
      rw [h2, h3] at hu9
      have hu0 := (huFrame 0 (by decide) (by decide) (by decide)).trans h0
      have hu1 := (huFrame 1 (by decide) (by decide) (by decide)).trans h1
      have hu2 := (huFrame 2 (by decide) (by decide) (by decide)).trans h2
      have hu3 := (huFrame 3 (by decide) (by decide) (by decide)).trans h3
      have hu4 := (huFrame 4 (by decide) (by decide) (by decide)).trans h4
      have hu5 := (huFrame 5 (by decide) (by decide) (by decide)).trans h5
      have hu6 := huFrame 6 (by decide) (by decide) (by decide)
      have hu7 := (huFrame 7 (by decide) (by decide) (by decide)).trans h7
      have hw : BitsAt (u.regs 0) u.mem weights := by
        intro i
        rw [hu0, huMem, hFrame _ (Or.inl (by have := i.isLt; omega))]
        exact hWeights i
      have hl : BitsAt (u.regs 8) u.mem (answerRow left o) := by
        intro i
        let k := finProdFinEquiv (o, i)
        have hk : k.val = s.regs 6 * A + i.val := by
          change i.val + A * s.regs 6 = s.regs 6 * A + i.val
          ac_rfl
        rw [hu8, huMem, Nat.add_assoc, ← hk, hFrame _ (Or.inl (by have := k.isLt; omega))]
        exact hLeft k
      have hr : BitsAt (u.regs 9) u.mem (answerRow right o) := by
        intro i
        let k := finProdFinEquiv (o, i)
        have hk : k.val = s.regs 6 * A + i.val := by
          change i.val + A * s.regs 6 = s.regs 6 * A + i.val
          ac_rfl
        rw [hu9, huMem, Nat.add_assoc, ← hk, hFrame _ (Or.inl (by have := k.isLt; omega))]
        exact hRight k
      obtain ⟨v, hv, hvQ, hvFrame⟩ := ExecWithin.rename_post rowDotBank_injective (x := u)
        (Q := fun v => v.regs 0 = x.regs 0 ∧ v.regs 3 = A ∧
          v.regs 4 = (contractAnswers weights left right o).val ∧ v.mem = s.mem) (by
          have hwa : Fits W (u.regs 0 + A) := hFit.of_le (by omega)
          have hla : Fits W (u.regs 8 + A) := hFit.of_le (by omega)
          have hra : Fits W (u.regs 9 + A) := hFit.of_le (by omega)
          obtain ⟨v, hv, hv0, _, _, hv3, hv4, hvMem⟩ := dotXorCode_execWithin weights
            (answerRow left o) (answerRow right o) (u.comap rowDotBank) hW hu3 hwa hla hra hw hl hr
          exact ⟨v, hv, hv0.trans hu0, hv3, hv4, hvMem.trans huMem⟩)
      obtain ⟨hv0, hv3, hv11, hvMem⟩ := hvQ
      change v.regs 0 = x.regs 0 at hv0
      change v.regs 3 = A at hv3
      change v.regs 11 = (contractAnswers weights left right o).val at hv11
      change v.mem = s.mem at hvMem
      have hv1 := (hvFrame 1 (by decide)).trans hu1
      have hv2 := (hvFrame 2 (by decide)).trans hu2
      have hv4 := (hvFrame 4 (by decide)).trans hu4
      have hv5 := (hvFrame 5 (by decide)).trans hu5
      have hv6 := (hvFrame 6 (by decide)).trans hu6
      have hv7 := (hvFrame 7 (by decide)).trans hu7
      have hDst : Fits W (x.regs 5 + s.regs 6) := hFit.of_le (by omega)
      have hInc : Fits W (s.regs 6 + 1) := hFit.of_le (by omega)
      apply WP.exists_execWithin
      unfold contractBody
      apply WP.seq
      apply WP.of_execWithin hu
      apply WP.seq
      apply WP.of_execWithin hv
      unfold rowStoreCode
      wram_exec [hv5, hv6, hv7, hv11, hDst, hInc]
      wram_simp [ContractInvariant, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
      constructor
      · intro j hj
        change Function.update v.mem (x.regs 5 + s.regs 6) (contractAnswers weights left right o).val
          (x.regs 5 + j.val) = _
        by_cases hEq : j.val = s.regs 6
        · have hjo : j = o := Fin.ext hEq
          rw [hEq, Function.update_self, hjo]
        · rw [Function.update_of_ne (by omega), hvMem]
          exact hPrefix j (by omega)
      · intro addr hOut
        change Function.update v.mem (x.regs 5 + s.regs 6)
          (contractAnswers weights left right o).val addr = _
        rw [Function.update_of_ne (by unfold Outside at hOut; omega), hvMem]
        exact hFrame addr (by unfold Outside at *; omega)) (by omega) hInit
  obtain ⟨h0, h1, h2, h3, h4, h5, _, _, hPrefix, hFrame⟩ := hy
  refine WP.of_execWithin he ⟨?_, h0, h1, h2, h3, h4, h5, fun j => hPrefix j j.isLt, hFrame⟩
  simp [hZero, Nat.mul_comm]

end DesignPIR.Lib.TreeClient
