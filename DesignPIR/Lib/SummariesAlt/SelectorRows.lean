import DesignPIR.Lib.Tables.TabulateLoops

/-! # Accumulating selector coefficients through a rank grid -/

namespace DesignPIR.Lib.SummariesAlt

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Tables Finset

private abbrev sizeA : Fin 18 := 0
private abbrev sizeB : Fin 18 := 1
private abbrev sizeC : Fin 18 := 2
private abbrev baseA : Fin 18 := 3
private abbrev baseB : Fin 18 := 4
private abbrev baseRank : Fin 18 := 5
private abbrev baseOut : Fin 18 := 6
private abbrev one : Fin 18 := 7
private abbrev zero : Fin 18 := 8
private abbrev gridSize : Fin 18 := 9
private abbrev cursor : Fin 18 := 10
private abbrev u : Fin 18 := 11
private abbrev v : Fin 18 := 12
private abbrev addr : Fin 18 := 13
private abbrev aBit : Fin 18 := 14
private abbrev bBit : Fin 18 := 15
private abbrev total : Fin 18 := 16
private abbrev outAddr : Fin 18 := 17

private def selectorRowsClear : Code Basis.standard 18 :=
  ram[addr ← baseOut + cursor; *addr ← zero; cursor ← cursor + one]

private def selectorRowsAdd : Code Basis.standard 18 :=
  ram[
    u ← cursor / sizeB; v ← cursor % sizeB;
    addr ← baseA + u; aBit ← *addr;
    addr ← baseB + v; bBit ← *addr;
    addr ← baseRank + cursor; outAddr ← *addr;
    outAddr ← baseOut + outAddr; total ← *outAddr;
    aBit ← aBit * bBit; total ← total ^^^ aBit;
    *outAddr ← total; cursor ← cursor + one
  ]

/-- Clear the output row and add each coefficient product at the rank of its union.
Registers 0–6 hold the two row lengths, the output length, the base addresses of the
two rows and rank grid, and the base address of the output. The input and output
use one word per coefficient. -/
def selectorRowsCode : Code Basis.standard 18 :=
  ram[
    one ← #1; zero ← #0; gridSize ← sizeA * sizeB; cursor ← #0;
    while cursor < sizeC do [⟪selectorRowsClear⟫];
    cursor ← #0;
    while cursor < gridSize do [⟪selectorRowsAdd⟫]
  ]

/-- The coefficient computed by the rank grid at output position `t`. -/
def selectorRowCoeff {A B C : ℕ} (a : Bits A) (b : Bits B)
    (rank : Fin (A * B) → Fin C) (t : Fin C) : F2 :=
  ∑ u : Fin A, ∑ v : Fin B, if rank (finProdFinEquiv (u, v)) = t then a u * b v else 0

/-- Preconditions for the word arrays of a rank-grid accumulation. The input arrays may
alias each other. The output is disjoint from each input. -/
structure SelectorRowsInput (W A B C aBase bBase rankBase outBase : ℕ)
    (a : Bits A) (b : Bits B) (rank : Fin (A * B) → Fin C) (x : Data 18) : Prop where
  width_pos : 0 < W
  a_end_fits : Fits W (aBase + A)
  b_end_fits : Fits W (bBase + B)
  rank_end_fits : Fits W (rankBase + A * B)
  out_end_fits : Fits W (outBase + C)
  a_out_disjoint : DisjointWords outBase C aBase A
  b_out_disjoint : DisjointWords outBase C bBase B
  rank_out_disjoint : DisjointWords outBase C rankBase (A * B)
  a_mem : ∀ i : Fin A, x.mem (aBase + i) = (a i).val
  b_mem : ∀ j : Fin B, x.mem (bBase + j) = (b j).val
  rank_mem : ∀ i : Fin (A * B), x.mem (rankBase + i) = (rank i).val
  a_size_reg : x.regs sizeA = A
  b_size_reg : x.regs sizeB = B
  c_size_reg : x.regs sizeC = C
  a_base_reg : x.regs baseA = aBase
  b_base_reg : x.regs baseB = bBase
  rank_base_reg : x.regs baseRank = rankBase
  out_base_reg : x.regs baseOut = outBase

/-- Contributions of the first `i` row-major positions of the rank grid. -/
private def selectorRowPrefix {A B C : ℕ} (a : Bits A) (b : Bits B)
    (rank : Fin (A * B) → Fin C) (i : ℕ) (t : Fin C) : F2 :=
  ∑ k ∈ univ.filter (fun k : Fin (A * B) => k.val < i),
    if rank k = t then a (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2 else 0

private theorem selector_row_prefix_zero {A B C : ℕ} (a : Bits A) (b : Bits B)
    (rank : Fin (A * B) → Fin C) (t : Fin C) :
    selectorRowPrefix a b rank 0 t = 0 := by simp [selectorRowPrefix]

private theorem selector_row_prefix_succ {A B C i : ℕ} (a : Bits A) (b : Bits B)
    (rank : Fin (A * B) → Fin C) (t : Fin C) (hi : i < A * B) :
    selectorRowPrefix a b rank (i + 1) t = selectorRowPrefix a b rank i t +
      if rank ⟨i, hi⟩ = t then a (finProdFinEquiv.symm ⟨i, hi⟩).1 *
        b (finProdFinEquiv.symm ⟨i, hi⟩).2 else 0 := by
  let k : Fin (A * B) := ⟨i, hi⟩
  have hset : univ.filter (fun l : Fin (A * B) => l.val < i + 1) =
      insert k (univ.filter (fun l : Fin (A * B) => l.val < i)) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k]
    omega
  unfold selectorRowPrefix
  rw [hset, sum_insert (by simp [k]), add_comm]

private theorem selector_row_prefix_full {A B C : ℕ} (a : Bits A) (b : Bits B)
    (rank : Fin (A * B) → Fin C) (t : Fin C) :
    selectorRowPrefix a b rank (A * B) t = selectorRowCoeff a b rank t := by
  unfold selectorRowPrefix selectorRowCoeff
  have hfull : univ.filter (fun k : Fin (A * B) => k.val < A * B) = univ := by
    ext k
    simp
  rw [hfull]
  let f (k : Fin (A * B)) : F2 :=
    if rank k = t then a (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2 else 0
  calc
    (∑ k, f k) = ∑ uv : Fin A × Fin B, f (finProdFinEquiv uv) :=
      (Equiv.sum_comp finProdFinEquiv f).symm
    _ = ∑ u : Fin A, ∑ v : Fin B,
        if rank (finProdFinEquiv (u, v)) = t then a u * b v else 0 := by
      rw [Fintype.sum_prod_type (fun uv => f (finProdFinEquiv uv))]
      simp only [f, Equiv.symm_apply_apply]

private theorem eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by
  have h := ZMod.val_lt a
  change a.val < 2 at h
  rcases (show a.val = 0 ∨ a.val = 1 by omega) with e | e
  · exact Or.inl (Fin.ext e)
  · exact Or.inr (Fin.ext e)

private theorem f2_val_mul (a b : F2) : (a * b).val = a.val * b.val := by
  rcases eq_zero_or_one a with rfl | rfl <;> rcases eq_zero_or_one b with rfl | rfl <;> decide

private theorem f2_val_xor (a b : F2) : (a + b).val = a.val ^^^ b.val := by
  rcases eq_zero_or_one a with rfl | rfl <;> rcases eq_zero_or_one b with rfl | rfl <;> decide

private theorem f2_val_fits {W : ℕ} (hW : 0 < W) (a : F2) : Fits W a.val := by
  have h := ZMod.val_lt a
  have hOne : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt hW)
  exact hOne.of_le (by change a.val < 2 at h; omega)

private theorem selector_rows_inputs_frame {W A B C aBase bBase rankBase outBase : ℕ}
    {a : Bits A} {b : Bits B} {rank : Fin (A * B) → Fin C} {x y : Data 18}
    (h : SelectorRowsInput W A B C aBase bBase rankBase outBase a b rank x)
    (hf : FrameWords x y outBase C)
    (hr : ∀ i : Fin 18, i.val < 7 → y.regs i = x.regs i) :
    SelectorRowsInput W A B C aBase bBase rankBase outBase a b rank y := by
  refine ⟨h.width_pos, h.a_end_fits, h.b_end_fits, h.rank_end_fits, h.out_end_fits,
    h.a_out_disjoint, h.b_out_disjoint, h.rank_out_disjoint, ?_, ?_, ?_,
    (hr _ (by decide)).trans h.a_size_reg, (hr _ (by decide)).trans h.b_size_reg,
    (hr _ (by decide)).trans h.c_size_reg, (hr _ (by decide)).trans h.a_base_reg,
    (hr _ (by decide)).trans h.b_base_reg, (hr _ (by decide)).trans h.rank_base_reg,
    (hr _ (by decide)).trans h.out_base_reg⟩
  · intro i
    rw [hf _ (outside_words_of_disjoint h.a_out_disjoint i.isLt), h.a_mem i]
  · intro j
    rw [hf _ (outside_words_of_disjoint h.b_out_disjoint j.isLt), h.b_mem j]
  · intro i
    rw [hf _ (outside_words_of_disjoint h.rank_out_disjoint i.isLt), h.rank_mem i]

private theorem clear_preserves_prefix {i : Fin 18} (hi : i.val < 10) :
    selectorRowsClear.Preserves i := by
  simp only [selectorRowsClear, Code.Preserves, Op.dest]
  repeat' constructor
  all_goals
    intro h
    first
    | contradiction
    | have e := congrArg Fin.val (Option.some.inj h)
      norm_num [addr, cursor] at e
      omega

private theorem add_preserves_prefix {i : Fin 18} (hi : i.val < 10) :
    selectorRowsAdd.Preserves i := by
  simp only [selectorRowsAdd, Code.Preserves, Op.dest]
  repeat' constructor
  all_goals
    intro h
    first
    | contradiction
    | have e := congrArg Fin.val (Option.some.inj h)
      norm_num [u, v, addr, aBit, bBit, outAddr, total, cursor] at e
      omega

private theorem selector_rows_clear_exec {W C outBase : ℕ} {x : Data 18}
    (hEnd : Fits W (outBase + C)) (hC : x.regs sizeC = C) (hOut : x.regs baseOut = outBase)
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0) (hInit : x.regs cursor = 0) :
    ∃ y, ExecWithin W (.loop (.lt cursor sizeC) selectorRowsClear) x y (5 * C + 2) ∧
      (∀ j : Fin C, y.mem (outBase + j) = 0) ∧ FrameWords x y outBase C := by
  let P (i : ℕ) (y : Data 18) :=
    (∀ k : Fin 18, k.val < 10 → y.regs k = x.regs k) ∧
      (∀ j < i, y.mem (outBase + j) = 0) ∧ FrameWords x y outBase C
  have hstart : P (x.regs cursor) x := by
    rw [hInit]
    exact ⟨fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩
  have hbody (y : Data 18) (hy : P (y.regs cursor) y) (hi : y.regs cursor < C) :
      ∃ z, ExecWithin W selectorRowsClear y z 3 ∧
        P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    have hOut' := (hy.1 baseOut (by decide)).trans hOut
    have hOne' := (hy.1 one (by decide)).trans hOne
    have hZero' := (hy.1 zero (by decide)).trans hZero
    have hInc : Fits W (y.regs cursor + 1) := hEnd.of_le (by omega)
    have hAddr : Fits W (outBase + y.regs cursor) := hEnd.of_le (by omega)
    obtain ⟨z, hz, hzi, hzm⟩ :
        ∃ z, ExecWithin W selectorRowsClear y z 3 ∧ z.regs cursor = y.regs cursor + 1 ∧
          z.mem = (y.write (outBase + y.regs cursor) 0).mem := by
      unfold selectorRowsClear
      wram_exec [hOut', hOne', hZero', hInc, hAddr]
      wram_simp [hOne', Data.write_mem]
    refine ⟨z, hz, ⟨fun k hk => (hz.regs_eq (clear_preserves_prefix hk)).trans (hy.1 k hk), ?_, ?_⟩, hzi⟩
    · intro j hj
      rw [hzm]
      by_cases he : j = y.regs cursor
      · rw [he, Data.write_mem_self]
      · rw [Data.write_mem_of_ne (by omega)]
        exact hy.2.1 j (by omega)
    · apply frame_words_trans hy.2.2
      intro k hk
      rw [hzm]
      exact frame_words_of_write hi k hk
  obtain ⟨y, he, hy, -⟩ := ExecWithin.loop_count (body := selectorRowsClear) (N := C) P
    (fun _ hp => (hp.1 sizeC (by decide)).trans hC) hbody (by omega) hstart
  exact ⟨y, he.mono (by rw [hInit]; omega), fun j => hy.2.1 j j.isLt, hy.2.2⟩

private theorem selector_rows_add_step_exec {W A B C aBase bBase rankBase outBase i : ℕ}
    {a : Bits A} {b : Bits B} {rank : Fin (A * B) → Fin C} {x : Data 18}
    (h : SelectorRowsInput W A B C aBase bBase rankBase outBase a b rank x)
    (hi : i < A * B) (hCursor : x.regs cursor = i) (hOne : x.regs one = 1)
    (hp : ∀ t : Fin C, x.mem (outBase + t) = (selectorRowPrefix a b rank i t).val) :
    ∃ y, ExecWithin W selectorRowsAdd x y 14 ∧ y.regs cursor = i + 1 ∧
      y.mem = (x.write (outBase + rank ⟨i, hi⟩)
        (selectorRowPrefix a b rank (i + 1) (rank ⟨i, hi⟩)).val).mem := by
  let k : Fin (A * B) := ⟨i, hi⟩
  let ab := finProdFinEquiv.symm k
  let t := rank k
  let p := a ab.1 * b ab.2
  let s := selectorRowPrefix a b rank i t
  have ha' : ab.1.val = i / B := rfl
  have hb' : ab.2.val = i % B := rfl
  have haRead := h.a_mem ab.1
  have hbRead := h.b_mem ab.2
  have hrRead := h.rank_mem k
  have htRead := hp t
  rw [ha'] at haRead
  rw [hb'] at hbRead
  change x.mem (rankBase + i) = t.val at hrRead
  have hA : Fits W (aBase + i / B) := by
    rw [← ha']
    exact h.a_end_fits.of_le (Nat.add_le_add_left ab.1.isLt.le _)
  have hB : Fits W (bBase + i % B) := by
    rw [← hb']
    exact h.b_end_fits.of_le (Nat.add_le_add_left ab.2.isLt.le _)
  have hR : Fits W (rankBase + i) := h.rank_end_fits.of_le (Nat.add_le_add_left hi.le _)
  have hOut : Fits W (outBase + t.val) := h.out_end_fits.of_le (Nat.add_le_add_left t.isLt.le _)
  have hInc : Fits W (i + 1) := h.rank_end_fits.of_le (by omega)
  have hDiv := hInc.of_le ((Nat.div_le_self i B).trans (by omega))
  have hMod := hInc.of_le ((Nat.mod_le i B).trans (by omega))
  have hMul : (a ab.1).val * (b ab.2).val = p.val := (f2_val_mul _ _).symm
  have hXor : (selectorRowPrefix a b rank i t).val ^^^ p.val = (s + p).val :=
    (f2_val_xor _ _).symm
  have hMulFits : Fits W ((a ab.1).val * (b ab.2).val) := hMul ▸ f2_val_fits h.width_pos p
  have hXorFits : Fits W ((selectorRowPrefix a b rank i t).val ^^^
      (a ab.1).val * (b ab.2).val) := by
    rw [hMul, hXor]
    exact f2_val_fits h.width_pos (s + p)
  have hNext : (s + p).val = (selectorRowPrefix a b rank (i + 1) t).val := by
    rw [selector_row_prefix_succ a b rank t hi]
    simp [s, p, t, ab, k]
  unfold selectorRowsAdd
  wram_exec [h.b_size_reg, h.a_base_reg, h.b_base_reg, h.rank_base_reg, h.out_base_reg,
    hCursor, hOne, haRead, hbRead, hrRead, htRead, hDiv, hMod, hA, hB, hR, hOut, hInc, hMulFits, hXorFits]
  wram_simp [hCursor, hOne, htRead, hMul, hXor, hNext, Data.write_mem]
  rfl

private theorem selector_rows_accumulate_exec {W A B C aBase bBase rankBase outBase : ℕ}
    {a : Bits A} {b : Bits B} {rank : Fin (A * B) → Fin C} {x : Data 18}
    (h : SelectorRowsInput W A B C aBase bBase rankBase outBase a b rank x)
    (hGrid : x.regs gridSize = A * B) (hOne : x.regs one = 1) (hInit : x.regs cursor = 0)
    (hZero : ∀ t : Fin C, x.mem (outBase + t) = 0) :
    ∃ y, ExecWithin W (.loop (.lt cursor gridSize) selectorRowsAdd) x y (16 * (A * B) + 2) ∧
      (∀ t : Fin C, y.mem (outBase + t) = (selectorRowCoeff a b rank t).val) ∧
      FrameWords x y outBase C := by
  let P (i : ℕ) (y : Data 18) :=
    (∀ k : Fin 18, k.val < 10 → y.regs k = x.regs k) ∧
    (∀ t : Fin C, y.mem (outBase + t) = (selectorRowPrefix a b rank i t).val) ∧
    FrameWords x y outBase C
  have hstart : P (x.regs cursor) x := by
    rw [hInit]
    refine ⟨fun _ _ => rfl, fun t => ?_, fun _ _ => rfl⟩
    rw [selector_row_prefix_zero, hZero t, ZMod.val_zero]
  have hbody (y : Data 18) (hy : P (y.regs cursor) y) (hi : y.regs cursor < A * B) :
      ∃ z, ExecWithin W selectorRowsAdd y z 14 ∧
        P (y.regs cursor + 1) z ∧ z.regs cursor = y.regs cursor + 1 := by
    let k : Fin (A * B) := ⟨y.regs cursor, hi⟩
    have hyIn := selector_rows_inputs_frame h hy.2.2 (fun i hi => hy.1 i (by omega))
    have hyOne := (hy.1 one (by decide)).trans hOne
    obtain ⟨z, hz, hzc, hzm⟩ := selector_rows_add_step_exec hyIn hi rfl hyOne hy.2.1
    refine ⟨z, hz, ⟨fun i hi => (hz.regs_eq (add_preserves_prefix hi)).trans (hy.1 i hi),
      ?_, ?_⟩, hzc⟩
    · intro t
      rw [hzm]
      by_cases ht : rank k = t
      · subst t
        exact Data.write_mem_self _ _ _
      · have hne : outBase + t.val ≠ outBase + (rank k).val := by
          intro he
          exact ht (Fin.ext (Nat.add_left_cancel he).symm)
        rw [Data.write_mem_of_ne hne, hy.2.1, selector_row_prefix_succ a b rank t hi,
          ite_eq_right ht, add_zero]
    · apply frame_words_trans hy.2.2
      intro j hj
      rw [hzm]
      exact frame_words_of_write (rank k).isLt j hj
  obtain ⟨y, he, hy, -⟩ := ExecWithin.loop_count (body := selectorRowsAdd) (N := A * B) P
    (fun _ hp => (hp.1 gridSize (by decide)).trans hGrid) hbody (by omega) hstart
  refine ⟨y, he.mono (by rw [hInit]; omega), fun t => ?_, hy.2.2⟩
  rw [hy.2.1, selector_row_prefix_full]

/-- The rank-grid routine computes the exact XOR convolution of the two input rows. -/
theorem selector_rows_exec {W A B C aBase bBase rankBase outBase : ℕ}
    {a : Bits A} {b : Bits B} {rank : Fin (A * B) → Fin C} {x : Data 18}
    (h : SelectorRowsInput W A B C aBase bBase rankBase outBase a b rank x) :
    ∃ y, ExecWithin W selectorRowsCode x y (5 * C + 16 * (A * B) + 10) ∧
      (∀ t : Fin C, y.mem (outBase + t) = (selectorRowCoeff a b rank t).val) ∧
      FrameWords x y outBase C := by
  have hGrid : Fits W (A * B) := h.rank_end_fits.of_le (Nat.le_add_left _ _)
  have hOne : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt h.width_pos)
  have hZero : Fits W 0 := hOne.of_le (by decide)
  unfold selectorRowsCode
  wram_exec [h.a_size_reg, h.b_size_reg, hGrid, hOne, hZero]
  apply WP.name
  intro setup hsetup
  have setupKeep (i : Fin 18) (hi : i.val < 7) : setup.regs i = x.regs i := by
    rw [hsetup]
    rw [Data.set_regs_of_ne (show i ≠ cursor from fun e => by
            have := congrArg Fin.val e; change i.val = 10 at this; omega),
        Data.set_regs_of_ne (show i ≠ gridSize from fun e => by
            have := congrArg Fin.val e; change i.val = 9 at this; omega),
        Data.set_regs_of_ne (show i ≠ zero from fun e => by
            have := congrArg Fin.val e; change i.val = 8 at this; omega),
        Data.set_regs_of_ne (show i ≠ one from fun e => by
            have := congrArg Fin.val e; change i.val = 7 at this; omega)]
  have setupC := (setupKeep sizeC (by decide)).trans h.c_size_reg
  have setupOut := (setupKeep baseOut (by decide)).trans h.out_base_reg
  have setupOne : setup.regs one = 1 := by rw [hsetup]; rfl
  have setupZero : setup.regs zero = 0 := by rw [hsetup]; rfl
  have setupInit : setup.regs cursor = 0 := by rw [hsetup]; rfl
  have setupGrid : setup.regs gridSize = A * B := by rw [hsetup]; rfl
  obtain ⟨clear, he, hclear, hframe⟩ :=
    selector_rows_clear_exec h.out_end_fits setupC setupOut setupOne setupZero setupInit
  apply WP.of_execWithin he
  wram_exec
  apply WP.name
  intro accumulate hacc
  have hAccMem : accumulate.mem = clear.mem := by rw [hacc]; rfl
  have hSetupMem : setup.mem = x.mem := by rw [hsetup]; rfl
  have hAccFrame : FrameWords x accumulate outBase C := by
    unfold FrameWords
    rw [hAccMem, ← hSetupMem]
    exact hframe
  have hAccKeep (i : Fin 18) (hi : i.val < 10) : accumulate.regs i = setup.regs i := by
    rw [hacc, Data.set_regs_of_ne (show i ≠ cursor from fun e => by
      have := congrArg Fin.val e; change i.val = 10 at this; omega)]
    exact he.regs_eq (clear_preserves_prefix hi)
  have hAccIn := selector_rows_inputs_frame h hAccFrame
    (fun i hi => (hAccKeep i (by omega)).trans (setupKeep i hi))
  have hAccGrid := (hAccKeep gridSize (by decide)).trans setupGrid
  have hAccOne := (hAccKeep one (by decide)).trans setupOne
  have hAccInit : accumulate.regs cursor = 0 := by rw [hacc]; rfl
  have hAccClear : ∀ j : Fin C, accumulate.mem (outBase + j) = 0 := by rw [hAccMem]; exact hclear
  obtain ⟨y, hey, hy, hyFrame⟩ :=
    selector_rows_accumulate_exec hAccIn hAccGrid hAccOne hAccInit hAccClear
  apply WP.of_execWithin hey
  exact ⟨by omega, hy, frame_words_trans hAccFrame hyFrame⟩

end DesignPIR.Lib.SummariesAlt
