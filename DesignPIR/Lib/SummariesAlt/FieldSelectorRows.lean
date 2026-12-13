import DesignPIR.Lib.RamKit.FieldOps
import DesignPIR.Lib.Summaries.SelectorConvolution
import DesignPIR.Lib.SummariesAlt.SelectorRows
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Bounded field-word convolution for a selector's monomial-union rank grid. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Tables Finset RamKit

private abbrev sizeA : Fin 25 := 0
private abbrev sizeB : Fin 25 := 1
private abbrev sizeC : Fin 25 := 2
private abbrev baseA : Fin 25 := 3
private abbrev baseB : Fin 25 := 4
private abbrev baseRank : Fin 25 := 5
private abbrev baseOut : Fin 25 := 6
private abbrev one : Fin 25 := 7
private abbrev zero : Fin 25 := 8
private abbrev gridSize : Fin 25 := 9
private abbrev cursor : Fin 25 := 10
private abbrev rowA : Fin 25 := 11
private abbrev rowB : Fin 25 := 12
private abbrev addr : Fin 25 := 13
private abbrev lhs : Fin 25 := 14
private abbrev rhs : Fin 25 := 15
private abbrev total : Fin 25 := 16
private abbrev outAddr : Fin 25 := 17
private abbrev modulus : Fin 25 := 18
private abbrev degree : Fin 25 := 19
private abbrev product : Fin 25 := 20

private def mulBank : Fin 9 → Fin 25 := ![lhs, rhs, modulus, degree, product, 21, 22, 23, 24]

private def indexedLoad (base index address dst : Fin 25) : Code Basis.standard 25 :=
  .seq (.op (.bin .add address base index)) (.op (.load dst address))

private def fieldRowsInit : Code Basis.standard 25 :=
  ram[one ← #1; zero ← #0; gridSize ← sizeA * sizeB; cursor ← #0]

private def fieldRowsClear : Code Basis.standard 25 :=
  ram[addr ← baseOut + cursor; *addr ← zero; cursor ← cursor + one]

private def fieldRowsAdd : Code Basis.standard 25 :=
  ram[
    rowA ← cursor / sizeB; rowB ← cursor % sizeB;
    ⟪indexedLoad baseA rowA addr lhs⟫;
    ⟪indexedLoad baseB rowB addr rhs⟫;
    ⟪indexedLoad baseRank cursor addr outAddr⟫;
    ⟪indexedLoad baseOut outAddr outAddr total⟫;
    ⟪fieldMulCode.rename mulBank⟫;
    total ← total ^^^ product; *outAddr ← total; cursor ← cursor + one
  ]

/-- Clear the output row, then accumulate the field product of each input pair at its union
rank. Slots 0–6 are the row lengths and word bases in `selectorRowsCode` order. Slots 18 and
19 hold the full monic modulus and its degree. All arrays use one word per entry. -/
def fieldSelectorRowsCode : Code Basis.standard 25 :=
  .seq fieldRowsInit <|
  .seq (.loop (.lt cursor sizeC) fieldRowsClear) <|
  .seq (.op (.const cursor 0)) (.loop (.lt cursor gridSize) fieldRowsAdd)

/-- Coefficient at rank `t`, in the same row-major order as the binary selector grid. -/
noncomputable def fieldSelectorRowCoeff {j A B C : ℕ} (a : Fin A → StageField j) (b : Fin B → StageField j)
    (rank : Fin (A * B) → Fin C) (t : Fin C) : StageField j :=
  ∑ u : Fin A, ∑ v : Fin B, if rank (finProdFinEquiv (u, v)) = t then a u * b v else 0

/-- The rank grid and both input rows are read-only. They may alias each other, and each is
disjoint from the output row. Each array's exclusive end fits a word and is at most `L`. -/
structure FieldSelectorRowsInput (W L j A B C aBase bBase rankBase outBase : ℕ)
    (a : Fin A → StageField j) (b : Fin B → StageField j)
    (rank : Fin (A * B) → Fin C) (x : Data 25) : Prop where
  width : stageFieldDegree j < W
  a_end_fits : Fits W (aBase + A)
  b_end_fits : Fits W (bBase + B)
  rank_end_fits : Fits W (rankBase + A * B)
  out_end_fits : Fits W (outBase + C)
  a_end_le : aBase + A ≤ L
  b_end_le : bBase + B ≤ L
  rank_end_le : rankBase + A * B ≤ L
  out_end_le : outBase + C ≤ L
  a_out_disjoint : DisjointWords outBase C aBase A
  b_out_disjoint : DisjointWords outBase C bBase B
  rank_out_disjoint : DisjointWords outBase C rankBase (A * B)
  a_mem : ∀ i : Fin A, x.mem (aBase + i) = stageWord j (a i)
  b_mem : ∀ i : Fin B, x.mem (bBase + i) = stageWord j (b i)
  rank_mem : ∀ i : Fin (A * B), x.mem (rankBase + i) = (rank i).val
  a_size_reg : x.regs sizeA = A
  b_size_reg : x.regs sizeB = B
  c_size_reg : x.regs sizeC = C
  a_base_reg : x.regs baseA = aBase
  b_base_reg : x.regs baseB = bBase
  rank_base_reg : x.regs baseRank = rankBase
  out_base_reg : x.regs baseOut = outBase
  modulus_reg : x.regs modulus = stageModulus j
  degree_reg : x.regs degree = stageFieldDegree j

private abbrev InputRegister (i : Fin 25) : Prop := i.val < 7 ∨ i = modulus ∨ i = degree
private abbrev LoopRegister (i : Fin 25) : Prop := i.val < 10 ∨ i = modulus ∨ i = degree

private theorem selector_input_frame {W L j A B C aBase bBase rankBase outBase : ℕ}
    {a : Fin A → StageField j} {b : Fin B → StageField j} {rank : Fin (A * B) → Fin C}
    {x y : Data 25} (h : FieldSelectorRowsInput W L j A B C aBase bBase rankBase outBase a b rank x)
    (hf : FrameWords x y outBase C) (hr : ∀ i, InputRegister i → y.regs i = x.regs i) :
    FieldSelectorRowsInput W L j A B C aBase bBase rankBase outBase a b rank y :=
  ⟨h.width, h.a_end_fits, h.b_end_fits, h.rank_end_fits, h.out_end_fits,
    h.a_end_le, h.b_end_le, h.rank_end_le, h.out_end_le,
    h.a_out_disjoint, h.b_out_disjoint, h.rank_out_disjoint,
    (fun i => (hf _ (outside_words_of_disjoint h.a_out_disjoint i.isLt)).trans (h.a_mem i)),
    (fun i => (hf _ (outside_words_of_disjoint h.b_out_disjoint i.isLt)).trans (h.b_mem i)),
    (fun i => (hf _ (outside_words_of_disjoint h.rank_out_disjoint i.isLt)).trans (h.rank_mem i)),
    (hr _ (by decide)).trans h.a_size_reg, (hr _ (by decide)).trans h.b_size_reg,
    (hr _ (by decide)).trans h.c_size_reg, (hr _ (by decide)).trans h.a_base_reg,
    (hr _ (by decide)).trans h.b_base_reg, (hr _ (by decide)).trans h.rank_base_reg,
    (hr _ (by decide)).trans h.out_base_reg, (hr _ (by decide)).trans h.modulus_reg,
    (hr _ (by decide)).trans h.degree_reg⟩

private theorem input_is_loop {i : Fin 25} (hi : InputRegister i) : LoopRegister i :=
  hi.imp (fun h => h.trans (by decide)) id

private noncomputable def fieldRowPrefix {j A B C : ℕ} (a : Fin A → StageField j) (b : Fin B → StageField j)
    (rank : Fin (A * B) → Fin C) (i : ℕ) (t : Fin C) : StageField j :=
  ∑ k ∈ univ.filter (fun k : Fin (A * B) => k.val < i),
    if rank k = t then a (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2 else 0

private theorem fieldRowPrefix_succ {j A B C i : ℕ} (a : Fin A → StageField j)
    (b : Fin B → StageField j) (rank : Fin (A * B) → Fin C) (t : Fin C) (hi : i < A * B) :
    fieldRowPrefix a b rank (i + 1) t = fieldRowPrefix a b rank i t +
      if rank ⟨i, hi⟩ = t then a (finProdFinEquiv.symm ⟨i, hi⟩).1 *
        b (finProdFinEquiv.symm ⟨i, hi⟩).2 else 0 := by
  let k : Fin (A * B) := ⟨i, hi⟩
  have hset : univ.filter (fun l : Fin (A * B) => l.val < i + 1) =
      insert k (univ.filter (fun l : Fin (A * B) => l.val < i)) := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, k]
    omega
  unfold fieldRowPrefix
  rw [hset, sum_insert (by simp [k]), add_comm]

private theorem fieldRowPrefix_full {j A B C : ℕ} (a : Fin A → StageField j)
    (b : Fin B → StageField j) (rank : Fin (A * B) → Fin C) (t : Fin C) :
    fieldRowPrefix a b rank (A * B) t = fieldSelectorRowCoeff a b rank t := by
  unfold fieldRowPrefix fieldSelectorRowCoeff
  have hfull : univ.filter (fun k : Fin (A * B) => k.val < A * B) = univ := by
    ext k
    simp
  rw [hfull]
  let f (k : Fin (A * B)) : StageField j :=
    if rank k = t then a (finProdFinEquiv.symm k).1 * b (finProdFinEquiv.symm k).2 else 0
  calc
    (∑ k, f k) = ∑ uv : Fin A × Fin B, f (finProdFinEquiv uv) := (finProdFinEquiv.sum_comp f).symm
    _ = _ := by
      rw [Fintype.sum_prod_type (fun uv => f (finProdFinEquiv uv))]
      simp only [f, Equiv.symm_apply_apply]

private theorem indexedLoad_execBounded {W L : ℕ} {x : Data 25} {base index address dst : Fin 25}
    {a v : ℕ} (ha : x.regs base + x.regs index = a) (hfit : Fits W a) (hbound : a < L)
    (hv : x.mem a = v) :
    ExecBounded W L (indexedLoad base index address dst) x ((x.set address a).set dst v) 2 := by
  let p := x.set address a
  have hEval : BinOp.add.eval (x.regs base) (x.regs index) = a := ha
  have hadd : ExecBounded W L (.op (.bin .add address base index)) x p 1 := by
    have he := ExecBounded.bin (L := L) (d := address) (f := .add) (x := x)
      (i := base) (j := index) (hEval.symm ▸ hfit)
    rw [hEval] at he
    exact he
  have haddr : p.regs address < L := by simpa [p] using hbound
  have hm : p.mem (p.regs address) = v := by simpa [p] using hv
  have hload : ExecBounded (B := Basis.standard) W L (.op (.load dst address)) p (p.set dst v) 1 := by
    simpa only [hm] using (ExecBounded.load (B := Basis.standard) (w := W) (d := dst) haddr)
  exact hadd.seq hload

private theorem fieldMul_bank_execBounded {W L j : ℕ} {x : Data 25} (hW : stageFieldDegree j < W)
    (a b : StageField j) (ha : x.regs lhs = stageWord j a) (hb : x.regs rhs = stageWord j b)
    (hg : x.regs modulus = stageModulus j) (hd : x.regs degree = stageFieldDegree j) :
    ∃ y, ExecBounded W L (fieldMulCode.rename mulBank) x y (11 * stageFieldDegree j + 6) ∧
      y.regs product = stageWord j (a * b) ∧ y.mem = x.mem ∧
      (∀ i, (∀ t, mulBank t ≠ i) → y.regs i = x.regs i) := by
  let Q (s : Data 9) := s.regs 4 = stageWord j (a * b) ∧ s.mem = x.mem
  obtain ⟨u, hu, hprod, _, _, hmem⟩ := stage_word_mul_code_exec_within j (x := x.comap mulBank)
    hW a b ha hb hg hd
  obtain ⟨y, hy, hyQ, hframe⟩ := TreeMain.execBounded_rename_post
    (x := x) (Q := Q) (by decide : Function.Injective mulBank)
    ⟨u, ExecBounded.of_execWithin_regOnly (by decide) hu, hprod, hmem⟩
  exact ⟨y, hy, hyQ.1, hyQ.2, hframe⟩

private theorem fieldRowsAdd_execBounded {W L j A B C aBase bBase rankBase outBase : ℕ}
    {a : Fin A → StageField j} {b : Fin B → StageField j} {rank : Fin (A * B) → Fin C}
    {x : Data 25} (h : FieldSelectorRowsInput W L j A B C aBase bBase rankBase outBase a b rank x)
    (hi : x.regs cursor < A * B) (hOne : x.regs one = 1)
    (hp : ∀ t : Fin C, x.mem (outBase + t) = stageWord j (fieldRowPrefix a b rank (x.regs cursor) t)) :
    ∃ y, ExecBounded W L fieldRowsAdd x y (11 * stageFieldDegree j + 19) ∧
      y.regs cursor = x.regs cursor + 1 ∧
      y.mem = (x.write (outBase + rank ⟨x.regs cursor, hi⟩)
        (stageWord j (fieldRowPrefix a b rank (x.regs cursor + 1) (rank ⟨x.regs cursor, hi⟩)))).mem := by
  let i := x.regs cursor
  let k : Fin (A * B) := ⟨i, hi⟩
  let uv := finProdFinEquiv.symm k
  let t := rank k
  let av := a uv.1
  let bv := b uv.2
  let old := fieldRowPrefix a b rank i t
  let aa := aBase + uv.1.val
  let ba := bBase + uv.2.val
  let ra := rankBase + i
  let oa := outBase + t.val
  have hincFit : Fits W (i + 1) := h.rank_end_fits.of_le
    ((Nat.succ_le_of_lt hi).trans (Nat.le_add_left _ _))
  have hdivFit : Fits W (x.regs cursor / x.regs sizeB) := hincFit.of_le
    ((Nat.div_le_self ..).trans (Nat.le_succ _))
  let q := x.set rowA (i / B)
  have hdiv : ExecBounded W L (.op (.bin .div rowA cursor sizeB)) x q 1 := by
    have he := ExecBounded.bin (L := L) (d := rowA) (f := .div) (x := x)
      (i := cursor) (j := sizeB) hdivFit
    wram_simp [q, i, h.b_size_reg] at he ⊢
    exact he
  have hmodFit : Fits W (q.regs cursor % q.regs sizeB) := by
    wram_simp [q, i, h.b_size_reg]
    exact hincFit.of_le ((Nat.mod_le ..).trans (Nat.le_succ _))
  let p := q.set rowB (i % B)
  have hmod : ExecBounded W L (.op (.bin .mod rowB cursor sizeB)) q p 1 := by
    have he := ExecBounded.bin (L := L) (d := rowB) (f := .mod) (x := q)
      (i := cursor) (j := sizeB) hmodFit
    wram_simp [p, q, i, h.b_size_reg] at he ⊢
    exact he
  let xa := (p.set addr aa).set lhs (stageWord j av)
  have haLoad : ExecBounded W L (indexedLoad baseA rowA addr lhs) p xa 2 :=
    indexedLoad_execBounded (by wram_simp [p, q, aa, h.a_base_reg]; rfl)
      (h.a_end_fits.of_le (Nat.add_le_add_left uv.1.isLt.le _))
      ((Nat.add_lt_add_left uv.1.isLt _).trans_le h.a_end_le) (h.a_mem uv.1)
  let xb := (xa.set addr ba).set rhs (stageWord j bv)
  have hbLoad : ExecBounded W L (indexedLoad baseB rowB addr rhs) xa xb 2 :=
    indexedLoad_execBounded (by wram_simp [xa, p, q, ba, h.b_base_reg]; rfl)
      (h.b_end_fits.of_le (Nat.add_le_add_left uv.2.isLt.le _))
      ((Nat.add_lt_add_left uv.2.isLt _).trans_le h.b_end_le) (h.b_mem uv.2)
  let xr := (xb.set addr ra).set outAddr t.val
  have hrLoad : ExecBounded W L (indexedLoad baseRank cursor addr outAddr) xb xr 2 :=
    indexedLoad_execBounded (by wram_simp [xb, xa, p, q, ra, i, h.rank_base_reg])
      (h.rank_end_fits.of_le (Nat.add_le_add_left hi.le _))
      ((Nat.add_lt_add_left hi _).trans_le h.rank_end_le) (h.rank_mem k)
  let xc := (xr.set outAddr oa).set total (stageWord j old)
  have hoLoad : ExecBounded W L (indexedLoad baseOut outAddr outAddr total) xr xc 2 :=
    indexedLoad_execBounded (by wram_simp [xr, xb, xa, p, q, oa, h.out_base_reg])
      (h.out_end_fits.of_le (Nat.add_le_add_left t.isLt.le _))
      ((Nat.add_lt_add_left t.isLt _).trans_le h.out_end_le) (hp t)
  obtain ⟨m, hm, hmProd, hmMem, hmFrame⟩ := fieldMul_bank_execBounded (L := L) (x := xc)
    h.width av bv (by wram_simp [xc, xr, xb, xa]) (by wram_simp [xc, xr, xb])
    (by wram_simp [xc, xr, xb, xa, p, q, h.modulus_reg])
    (by wram_simp [xc, xr, xb, xa, p, q, h.degree_reg])
  have hmTotal : m.regs total = stageWord j old := by
    rw [hmFrame total (by decide)]
    wram_simp [xc]
  have hmAddr : m.regs outAddr = oa := by rw [hmFrame outAddr (by decide)]; wram_simp [xc]
  have hmCursor : m.regs cursor = i := by
    rw [hmFrame cursor (by decide)]
    wram_simp [xc, xr, xb, xa, p, q, i]
  have hmOne : m.regs one = 1 := by
    rw [hmFrame one (by decide)]
    wram_simp [xc, xr, xb, xa, p, q, hOne]
  let outValue := stageWord j (old + av * bv)
  let s := m.set total outValue
  have hs : ExecBounded W L (.op (.bin .xor total total product)) m s 1 :=
    (ExecBoundedExact.of_exec_regOnly
      (show IsRegOnlyCode (.op (Op.bin .xor total total product)) from trivial)
      (stage_add_exec j h.width.le hmTotal hmProd)).within
  let z := s.write oa outValue
  have hz : ExecBounded (B := Basis.standard) W L (.op (.store outAddr total)) s z 1 := by
    have haddr : s.regs outAddr < L := by
      wram_simp [s, hmAddr, oa]
      exact (Nat.add_lt_add_left t.isLt _).trans_le h.out_end_le
    have he := ExecBounded.store (B := Basis.standard) (w := W) (s := total) haddr
    simpa only [z, s, Data.set_regs_of_ne (show outAddr ≠ total by decide), Data.set_regs_self, hmAddr] using he
  have hval : BinOp.add.eval (z.regs cursor) (z.regs one) = i + 1 :=
    by wram_simp [z, s, hmCursor, hmOne]
  let y := z.set cursor (i + 1)
  have hy : ExecBounded W L (.op (.bin .add cursor cursor one)) z y 1 := by
    have he := ExecBounded.bin (L := L) (d := cursor) (f := .add) (x := z)
      (i := cursor) (j := one) (hval.symm ▸ hincFit)
    rw [hval] at he
    exact he
  have hout : outValue = stageWord j (fieldRowPrefix a b rank (i + 1) t) := by
    unfold outValue
    rw [fieldRowPrefix_succ a b rank t hi, ite_eq_left (rfl : rank k = t)]
  refine ⟨y, ?_, by wram_simp [y, i], ?_⟩
  · unfold fieldRowsAdd
    exact (hdiv.seq (hmod.seq (haLoad.seq (hbLoad.seq (hrLoad.seq
      (hoLoad.seq (hm.seq (hs.seq (hz.seq hy))))))))).mono (by omega)
  · simp only [y, z, s, Data.set_mem, Data.write_mem, hmMem, xc, xr, xb, xa, p, q, oa, hout, t, k, i]

private theorem clear_preserves (i : Fin 25) (hi : LoopRegister i) :
    (.loop (.lt cursor sizeC) fieldRowsClear : Code Basis.standard 25).Preserves i :=
  (by decide : ∀ i, LoopRegister i →
    (.loop (.lt cursor sizeC) fieldRowsClear : Code Basis.standard 25).Preserves i) i hi

private theorem fieldRowsClear_execBounded {W L C outBase : ℕ} {x : Data 25}
    (hEnd : Fits W (outBase + C)) (hBelow : outBase + C ≤ L)
    (hC : x.regs sizeC = C) (hOut : x.regs baseOut = outBase)
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0) (hInit : x.regs cursor = 0) :
    ∃ y, ExecBounded W L (.loop (.lt cursor sizeC) fieldRowsClear) x y (5 * C + 2) ∧
      (∀ j : Fin C, y.mem (outBase + j) = 0) ∧ FrameWords x y outBase C := by
  let P (i : ℕ) (y : Data 25) :=
    (∀ k, LoopRegister k → y.regs k = x.regs k) ∧
      (∀ j < i, y.mem (outBase + j) = 0) ∧ FrameWords x y outBase C
  have hstart : P (x.regs cursor) x := by
    rw [hInit]
    exact ⟨fun _ _ => rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  have hbody (s : Data 25) (hs : P (s.regs cursor) s) (hi : s.regs cursor < C) :
      ∃ u, ExecBounded W L fieldRowsClear s u 3 ∧ P (s.regs cursor + 1) u ∧
        u.regs cursor = s.regs cursor + 1 := by
    let i := s.regs cursor
    let address := outBase + i
    let p := s.set addr address
    let q := p.write address 0
    let u := q.set cursor (i + 1)
    have hbase := (hs.1 baseOut (by decide)).trans hOut
    have hone := (hs.1 one (by decide)).trans hOne
    have hzero := (hs.1 zero (by decide)).trans hZero
    have hadd : BinOp.add.eval (s.regs baseOut) (s.regs cursor) = address := by
      rw [BinOp.eval, hbase]
    have hfit : Fits W address := hEnd.of_le (Nat.add_le_add_left hi.le _)
    have hp : ExecBounded W L (.op (.bin .add addr baseOut cursor)) s p 1 := by
      have he := ExecBounded.bin (L := L) (d := addr) (f := .add) (x := s)
        (i := baseOut) (j := cursor) (hadd.symm ▸ hfit)
      rw [hadd] at he
      exact he
    have haddr : p.regs addr < L := by
      wram_simp [p]
      exact (Nat.add_lt_add_left hi _).trans_le hBelow
    have hq : ExecBounded (B := Basis.standard) W L (.op (.store addr zero)) p q 1 := by
      have he := ExecBounded.store (B := Basis.standard) (w := W) (s := zero) haddr
      simpa only [q, p, Data.set_regs_self, Data.set_regs_of_ne (show zero ≠ addr by decide), hzero] using he
    have hinc : BinOp.add.eval (q.regs cursor) (q.regs one) = i + 1 := by
      wram_simp [q, p, i, hone]
    have hincFit : Fits W (i + 1) := hEnd.of_le
      ((Nat.succ_le_of_lt hi).trans (Nat.le_add_left _ _))
    have hu : ExecBounded W L (.op (.bin .add cursor cursor one)) q u 1 := by
      have he := ExecBounded.bin (L := L) (d := cursor) (f := .add) (x := q)
        (i := cursor) (j := one) (hinc.symm ▸ hincFit)
      rw [hinc] at he
      exact he
    have hstep : ExecBounded W L fieldRowsClear s u 3 := hp.seq (hq.seq hu)
    refine ⟨u, hstep, ⟨fun k hk => (hstep.regs_eq (clear_preserves k hk)).trans (hs.1 k hk),
      ?_, ?_⟩, by simp [u, i]⟩
    · intro j hj
      change Function.update s.mem address 0 (outBase + j) = 0
      by_cases he : j = i
      · rw [he, Function.update_self]
      · rw [Function.update_of_ne (by unfold address; omega)]
        exact hs.2.1 j (by omega)
    · exact frame_words_trans hs.2.2 (frame_words_of_write (x := p) hi)
  obtain ⟨y, he, hy, _⟩ := TreeMain.execBounded_loop_count P
    (fun _ h => (h.1 sizeC (by decide)).trans hC) hbody (by omega) hstart
  exact ⟨y, he.mono (by rw [hInit]; omega), fun j => hy.2.1 j j.isLt, hy.2.2⟩

private theorem fieldRowsAccumulate_execBounded {W L j A B C aBase bBase rankBase outBase : ℕ}
    {a : Fin A → StageField j} {b : Fin B → StageField j} {rank : Fin (A * B) → Fin C}
    {x : Data 25} (h : FieldSelectorRowsInput W L j A B C aBase bBase rankBase outBase a b rank x)
    (hGrid : x.regs gridSize = A * B) (hOne : x.regs one = 1) (hInit : x.regs cursor = 0)
    (hZero : ∀ t : Fin C, x.mem (outBase + t) = 0) :
    ∃ y, ExecBounded W L (.loop (.lt cursor gridSize) fieldRowsAdd) x y
        ((11 * stageFieldDegree j + 21) * (A * B) + 2) ∧
      (∀ t : Fin C, y.mem (outBase + t) = stageWord j (fieldSelectorRowCoeff a b rank t)) ∧
      FrameWords x y outBase C := by
  let P (i : ℕ) (y : Data 25) :=
    (∀ k, LoopRegister k → y.regs k = x.regs k) ∧
    (∀ t : Fin C, y.mem (outBase + t) = stageWord j (fieldRowPrefix a b rank i t)) ∧
    FrameWords x y outBase C
  have hstart : P (x.regs cursor) x := by
    rw [hInit]
    refine ⟨fun _ _ => rfl, fun t => ?_, fun _ _ => rfl⟩
    simp [hZero t, fieldRowPrefix, stage_word_zero]
  have hpres : ∀ k, LoopRegister k → fieldRowsAdd.Preserves k := by decide
  have hbody (s : Data 25) (hs : P (s.regs cursor) s) (hi : s.regs cursor < A * B) :
      ∃ u, ExecBounded W L fieldRowsAdd s u (11 * stageFieldDegree j + 19) ∧
        P (s.regs cursor + 1) u ∧ u.regs cursor = s.regs cursor + 1 := by
    let k : Fin (A * B) := ⟨s.regs cursor, hi⟩
    have hIn := selector_input_frame h hs.2.2 (fun i hi => hs.1 i (input_is_loop hi))
    obtain ⟨u, hu, huIndex, huMem⟩ := fieldRowsAdd_execBounded hIn hi
      ((hs.1 one (by decide)).trans hOne) hs.2.1
    refine ⟨u, hu, ⟨fun i hi => (hu.regs_eq (hpres i hi)).trans (hs.1 i hi), ?_, ?_⟩, huIndex⟩
    · intro t
      rw [huMem]
      by_cases ht : rank k = t
      · subst t
        exact Data.write_mem_self _ _ _
      · have hne : outBase + t.val ≠ outBase + (rank k).val := by
          intro he
          exact ht (Fin.ext (Nat.add_left_cancel he).symm)
        rw [Data.write_mem_of_ne hne, hs.2.1, fieldRowPrefix_succ a b rank t hi, ite_eq_right ht, add_zero]
    · apply frame_words_trans hs.2.2
      intro addr ha
      rw [huMem]
      exact frame_words_of_write (rank k).isLt addr ha
  obtain ⟨y, he, hy, _⟩ := TreeMain.execBounded_loop_count P
    (fun _ hp => (hp.1 gridSize (by decide)).trans hGrid) hbody (by omega) hstart
  refine ⟨y, he.mono ?_, fun t => ?_, hy.2.2⟩
  · simp only [hInit, Nat.sub_zero, Nat.add_assoc]
    rw [Nat.mul_comm]
  · rw [hy.2.1, fieldRowPrefix_full]

/-- Bounded execution of the field-selector convolution, including clearing the output row.
All words outside the output and the field and layout registers are preserved. -/
theorem field_selector_rows_execBounded {W L j A B C aBase bBase rankBase outBase : ℕ}
    {a : Fin A → StageField j} {b : Fin B → StageField j} {rank : Fin (A * B) → Fin C} {x : Data 25}
    (h : FieldSelectorRowsInput W L j A B C aBase bBase rankBase outBase a b rank x) :
    ∃ y, ExecBounded W L fieldSelectorRowsCode x y (5 * C + (11 * stageFieldDegree j + 21) * (A * B) + 9) ∧
      (∀ t : Fin C, y.mem (outBase + t) = stageWord j (fieldSelectorRowCoeff a b rank t)) ∧
      FrameWords x y outBase C ∧
      ∀ i : Fin 25, i.val < 7 ∨ i = 18 ∨ i = 19 → y.regs i = x.regs i := by
  have hW : 0 < W := Nat.zero_lt_of_lt h.width
  have hOne := fits_one hW.ne'
  have hZero := fits_zero W
  have hGrid : Fits W (A * B) := h.rank_end_fits.of_le (Nat.le_add_left _ _)
  have hsetup : ∃ y, Exec W fieldRowsInit x y 4 ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧
      y.regs gridSize = A * B ∧ y.regs cursor = 0 ∧ y.mem = x.mem := by
    unfold fieldRowsInit
    wram_exec [hOne, hZero, h.a_size_reg, h.b_size_reg, hGrid]
    wram_simp [h.a_size_reg, h.b_size_reg]
  obtain ⟨s, hs, hsOne, hsZero, hsGrid, hsCursor, hsMem⟩ := hsetup
  have hsKeep : ∀ i, InputRegister i → s.regs i = x.regs i := fun i hi => hs.regs_eq
    ((by decide : ∀ i, InputRegister i → fieldRowsInit.Preserves i) i hi)
  obtain ⟨c, hc, hcZero, hcFrame⟩ := fieldRowsClear_execBounded (L := L) h.out_end_fits h.out_end_le
    ((hsKeep sizeC (by decide)).trans h.c_size_reg) ((hsKeep baseOut (by decide)).trans h.out_base_reg)
    hsOne hsZero hsCursor
  let p := c.set cursor 0
  have hp : ExecBounded (B := Basis.standard) W L (.op (.const cursor 0)) c p 1 := ExecBounded.const hZero
  have hpFrame : FrameWords x p outBase C := fun addr ha =>
    (hcFrame addr ha).trans (congrFun hsMem addr)
  have hpKeep (i : Fin 25) (hi : LoopRegister i) : p.regs i = s.regs i :=
    (hp.regs_eq ((by decide : ∀ i, LoopRegister i →
      (.op (.const cursor 0) : Code Basis.standard 25).Preserves i) i hi)).trans
      (hc.regs_eq (clear_preserves i hi))
  have hpIn := selector_input_frame h hpFrame (fun i hi => (hpKeep i (input_is_loop hi)).trans (hsKeep i hi))
  obtain ⟨y, hy, hyCoeff, hyFrame⟩ := fieldRowsAccumulate_execBounded hpIn
    ((hpKeep gridSize (by decide)).trans hsGrid) ((hpKeep one (by decide)).trans hsOne)
    (by wram_simp [p]) hcZero
  have hsBound : ExecBounded W L fieldRowsInit x s 4 :=
    (ExecBoundedExact.of_exec_regOnly (by decide) hs).within
  have hrun : ExecBounded W L fieldSelectorRowsCode x y
      (5 * C + (11 * stageFieldDegree j + 21) * (A * B) + 9) :=
    (hsBound.seq (hc.seq (hp.seq hy))).mono (by omega)
  exact ⟨y, hrun, hyCoeff, frame_words_trans hpFrame hyFrame, fun i hi => hrun.regs_eq
    ((by decide : ∀ i, InputRegister i → fieldSelectorRowsCode.Preserves i) i hi)⟩

/-- The same union convolution over the stage field before assigning the output ranks. -/
noncomputable def fieldSelectorUnionCoeff {X : Type} [DecidableEq X] {j A B : ℕ}
    (aSets : Fin A → Finset X) (bSets : Fin B → Finset X)
    (a : Fin A → StageField j) (b : Fin B → StageField j) (t : Finset X) : StageField j :=
  ∑ u : Fin A, ∑ v : Fin B, if aSets u ∪ bSets v = t then a u * b v else 0

private theorem cubeMono_union {X : Type} [Fintype X] [DecidableEq X]
    (s t : Finset X) (x : X → F2) : cubeMono (s ∪ t) x = cubeMono s x * cubeMono t x := by
  obtain ⟨r, rfl⟩ := (BooleanCube.indEquiv (S := X)).surjective x
  change cubeMono (s ∪ t) (ind r) = cubeMono s (ind r) * cubeMono t (ind r)
  by_cases hs : s ⊆ r <;> by_cases ht : t ⊆ r <;>
    simp [BooleanCube.cubeMono_ind, union_subset_iff, hs, ht]

private theorem eval_fieldSelectorUnionCoeff {X : Type} [Fintype X] [DecidableEq X] {j A B : ℕ}
    (aSets : Fin A → Finset X) (bSets : Fin B → Finset X)
    (a : Fin A → StageField j) (b : Fin B → StageField j) (x : X → F2) :
    (∑ t : Finset X, cubeMono t x • fieldSelectorUnionCoeff aSets bSets a b t) =
      (∑ u : Fin A, cubeMono (aSets u) x • a u) * (∑ v : Fin B, cubeMono (bSets v) x • b v) := by
  let embed := algebraMap F2 (StageField j)
  calc
    _ = ∑ u : Fin A, ∑ v : Fin B, ∑ t : Finset X,
        if aSets u ∪ bSets v = t then embed (cubeMono t x) * (a u * b v) else 0 := by
      simp only [fieldSelectorUnionCoeff, Algebra.smul_def, mul_sum, mul_ite, mul_zero, embed]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ u : Fin A, ∑ v : Fin B, embed (cubeMono (aSets u ∪ bSets v) x) * (a u * b v) := by
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp
    _ = _ := by
      simp only [Algebra.smul_def, sum_mul, mul_sum, cubeMono_union, map_mul, embed]
      rw [sum_comm (s := (univ : Finset (Fin A))) (t := (univ : Finset (Fin B)))]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

/-- The stage-field convolution gives the coefficient function of the pointwise product on the
Boolean cube. The multiplication of cube monomials uses union of their supports. -/
theorem fieldSelectorUnionCoeff_eq_cubeCoeff {X : Type} [Fintype X] [DecidableEq X] {j A B : ℕ}
    (aSets : Fin A → Finset X) (bSets : Fin B → Finset X)
    (a : Fin A → StageField j) (b : Fin B → StageField j) (f g : (X → F2) → StageField j)
    (ha : ∀ x, f x = ∑ u : Fin A, cubeMono (aSets u) x • a u)
    (hb : ∀ x, g x = ∑ v : Fin B, cubeMono (bSets v) x • b v) :
    fieldSelectorUnionCoeff aSets bSets a b = cubeCoeff (fun x => f x * g x) := by
  apply BooleanCube.eq_cubeCoeff_of_eq_sum
  intro x
  rw [ha x, hb x]
  exact (eval_fieldSelectorUnionCoeff aSets bSets a b x).symm

/-- A rank grid whose entry denotes the union represents the same field-valued convolution.
This applies to any injection of the output ranks into the monomial dictionary. -/
theorem fieldSelectorRowCoeff_eq_unionCoeff {X : Type} [DecidableEq X] {j A B C : ℕ}
    (aSets : Fin A → Finset X) (bSets : Fin B → Finset X) (out : Fin C ↪ Finset X)
    (a : Fin A → StageField j) (b : Fin B → StageField j) (rank : Fin (A * B) → Fin C)
    (hRank : ∀ u v, out (rank (finProdFinEquiv (u, v))) = aSets u ∪ bSets v) (t : Fin C) :
    fieldSelectorRowCoeff a b rank t = fieldSelectorUnionCoeff aSets bSets a b (out t) := by
  unfold fieldSelectorRowCoeff fieldSelectorUnionCoeff
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [← hRank u v, out.injective.eq_iff]

/-- The ranked field output gives the cube coefficient at the monomial assigned to its slot. -/
theorem fieldSelectorRowCoeff_eq_cubeCoeff {X : Type} [Fintype X] [DecidableEq X] {j A B C : ℕ}
    (aSets : Fin A → Finset X) (bSets : Fin B → Finset X) (out : Fin C ↪ Finset X)
    (a : Fin A → StageField j) (b : Fin B → StageField j) (rank : Fin (A * B) → Fin C)
    (hRank : ∀ u v, out (rank (finProdFinEquiv (u, v))) = aSets u ∪ bSets v)
    (f g : (X → F2) → StageField j)
    (ha : ∀ x, f x = ∑ u : Fin A, cubeMono (aSets u) x • a u)
    (hb : ∀ x, g x = ∑ v : Fin B, cubeMono (bSets v) x • b v) (t : Fin C) :
    fieldSelectorRowCoeff a b rank t = cubeCoeff (fun x => f x * g x) (out t) := by
  rw [fieldSelectorRowCoeff_eq_unionCoeff aSets bSets out a b rank hRank,
    fieldSelectorUnionCoeff_eq_cubeCoeff aSets bSets a b f g ha hb]

/-- On embedded binary inputs the field routine gives the embedded binary rank-grid result. -/
theorem fieldSelectorRowCoeff_of_bits {j A B C : ℕ} (a : Bits A) (b : Bits B)
    (rank : Fin (A * B) → Fin C) (t : Fin C) :
    fieldSelectorRowCoeff (fun u => algebraMap F2 (StageField j) (a u))
        (fun v => algebraMap F2 (StageField j) (b v)) rank t =
      algebraMap F2 (StageField j) (selectorRowCoeff a b rank t) := by
  simp only [fieldSelectorRowCoeff, selectorRowCoeff, map_sum, apply_ite, map_mul, map_zero]

private def projectRowStep : Code Basis.standard 25 :=
  ram[
    ⟪indexedLoad baseOut cursor outAddr rhs⟫; lhs ← rowB;
    ⟪fieldMulCode.rename mulBank⟫;
    total ← product &&& one; *outAddr ← total; cursor ← cursor + one
  ]

/-- Multiply each field coefficient by the terminal scalar in register 12 and project to its
binary coefficient in place. The length and base stay in registers 2 and 6, and the field modulus
and degree are supplied in registers 18 and 19. -/
def fieldSelectorProjectCode : Code Basis.standard 25 :=
  ram[one ← #1; cursor ← #0; while cursor < sizeC do [⟪projectRowStep⟫]]

private theorem projectRowStep_execBounded {W L j C base : ℕ} {x : Data 25}
    (hW : stageFieldDegree j < W) (hfit : Fits W (base + C)) (hbelow : base + C ≤ L)
    (hbase : x.regs baseOut = base) (hOne : x.regs one = 1)
    (hmod : x.regs modulus = stageModulus j) (hdeg : x.regs degree = stageFieldDegree j)
    (ζ c : StageField j) (hscalar : x.regs rowB = stageWord j ζ) (hi : x.regs cursor < C)
    (hread : x.mem (base + x.regs cursor) = stageWord j c) :
    ∃ y, ExecBounded W L projectRowStep x y (11 * stageFieldDegree j + 12) ∧
      y.regs cursor = x.regs cursor + 1 ∧
      y.mem = (x.write (base + x.regs cursor) (stageProjection j (ζ * c)).val).mem := by
  let i := x.regs cursor
  let address := base + i
  let p := (x.set outAddr address).set rhs (stageWord j c)
  have haddr : address < L := (Nat.add_lt_add_left hi _).trans_le hbelow
  have hp : ExecBounded W L (indexedLoad baseOut cursor outAddr rhs) x p 2 :=
    indexedLoad_execBounded (by rw [hbase]) (hfit.of_le (Nat.add_le_add_left hi.le _)) haddr hread
  let q := p.set lhs (stageWord j ζ)
  have hq : ExecBounded (B := Basis.standard) W L (.op (.copy lhs rowB)) p q 1 := by
    have he := ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := p) (d := lhs) (s := rowB)
    have h : p.regs rowB = stageWord j ζ := by wram_simp [p, hscalar]
    simpa only [q, h] using he
  obtain ⟨m, hm, hmProd, hmMem, hmFrame⟩ := fieldMul_bank_execBounded (L := L) (x := q)
    hW ζ c (by wram_simp [q]) (by wram_simp [q, p])
    (by wram_simp [q, p, hmod]) (by wram_simp [q, p, hdeg])
  have hmOne : m.regs one = 1 := by rw [hmFrame one (by decide)]; wram_simp [q, p, hOne]
  have hmAddr : m.regs outAddr = address := by rw [hmFrame outAddr (by decide)]; wram_simp [q, p]
  have hmCursor : m.regs cursor = i := by rw [hmFrame cursor (by decide)]; wram_simp [q, p, i]
  let bit := (stageProjection j (ζ * c)).val
  have hand : BinOp.and.eval (m.regs product) (m.regs one) = bit := by
    rw [BinOp.eval, hmProd, hmOne]
    simpa only [wordBit, Nat.shiftRight_zero, bit] using (stage_projection_val_eq_low_bit j (ζ * c)).symm
  have hbit : Fits W bit := (ZMod.val_lt _).trans_le
    (Nat.pow_le_pow_right two_pos (Nat.zero_lt_of_lt hW))
  let s := m.set total bit
  have hs : ExecBounded W L (.op (.bin .and total product one)) m s 1 := by
    have he := ExecBounded.bin (L := L) (d := total) (f := .and) (x := m)
      (i := product) (j := one) (hand.symm ▸ hbit)
    rw [hand] at he
    exact he
  let z := s.write address bit
  have hz : ExecBounded (B := Basis.standard) W L (.op (.store outAddr total)) s z 1 := by
    have h : s.regs outAddr < L := by wram_simp [s, hmAddr]; exact haddr
    have he := ExecBounded.store (B := Basis.standard) (w := W) (s := total) h
    simpa only [z, s, Data.set_regs_of_ne (show outAddr ≠ total by decide), Data.set_regs_self, hmAddr] using he
  have hinc : BinOp.add.eval (z.regs cursor) (z.regs one) = i + 1 := by
    wram_simp [z, s, hmCursor, hmOne]
  have hincFit : Fits W (i + 1) := hfit.of_le
    ((Nat.succ_le_of_lt hi).trans (Nat.le_add_left _ _))
  let y := z.set cursor (i + 1)
  have hy : ExecBounded W L (.op (.bin .add cursor cursor one)) z y 1 := by
    have he := ExecBounded.bin (L := L) (d := cursor) (f := .add) (x := z)
      (i := cursor) (j := one) (hinc.symm ▸ hincFit)
    rw [hinc] at he
    exact he
  refine ⟨y, ?_, by wram_simp [y, i], ?_⟩
  · unfold projectRowStep
    exact (hp.seq (hq.seq (hm.seq (hs.seq (hz.seq hy))))).mono (by omega)
  · simp only [y, z, s, Data.set_mem, Data.write_mem, hmMem, q, p, address, bit, i]

private abbrev ProjectionRegister (i : Fin 25) : Prop :=
  i ∈ ([sizeC, baseOut, one, rowB, modulus, degree] : List (Fin 25))

/-- The in-place terminal pass yields the binary row of projected field coefficients, leaving
all other memory unchanged. -/
theorem field_selector_project_execBounded {W L j C base : ℕ} {x : Data 25}
    (hW : stageFieldDegree j < W) (hfit : Fits W (base + C)) (hbelow : base + C ≤ L)
    (hsize : x.regs sizeC = C) (hbase : x.regs baseOut = base)
    (hmod : x.regs modulus = stageModulus j) (hdeg : x.regs degree = stageFieldDegree j)
    (ζ : StageField j) (row : Fin C → StageField j) (hscalar : x.regs rowB = stageWord j ζ)
    (hrow : ∀ t : Fin C, x.mem (base + t) = stageWord j (row t)) :
    ∃ y, ExecBounded W L fieldSelectorProjectCode x y ((11 * stageFieldDegree j + 14) * C + 4) ∧
      (∀ t : Fin C, y.mem (base + t) = (stageProjection j (ζ * row t)).val) ∧ FrameWords x y base C ∧
      ∀ i : Fin 25, i.val < 7 ∨ i = 12 ∨ i = 18 ∨ i = 19 → y.regs i = x.regs i := by
  let a := x.set one 1
  let b := a.set cursor 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const one 1)) x a 1 :=
    ExecBounded.const (fits_one (Nat.zero_lt_of_lt hW).ne')
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const cursor 0)) a b 1 :=
    ExecBounded.const (fits_zero W)
  let P (i : ℕ) (s : Data 25) := (∀ k, ProjectionRegister k → s.regs k = b.regs k) ∧
    (∀ t : Fin C, s.mem (base + t) =
      if t.val < i then (stageProjection j (ζ * row t)).val else stageWord j (row t)) ∧
    FrameWords x s base C
  have hstart : P (b.regs cursor) b := by
    refine ⟨fun _ _ => rfl, fun t => ?_, fun _ _ => rfl⟩
    wram_simp [a, b, hrow t]
  have hpres : ∀ k, ProjectionRegister k → projectRowStep.Preserves k := by decide
  have hbody (s : Data 25) (hs : P (s.regs cursor) s) (hi : s.regs cursor < C) :
      ∃ u, ExecBounded W L projectRowStep s u (11 * stageFieldDegree j + 12) ∧
        P (s.regs cursor + 1) u ∧ u.regs cursor = s.regs cursor + 1 := by
    let t : Fin C := ⟨s.regs cursor, hi⟩
    have read := hs.2.1 t
    rw [ite_eq_right (Nat.lt_irrefl _)] at read
    obtain ⟨u, hu, huIndex, huMem⟩ := projectRowStep_execBounded hW hfit hbelow
      ((hs.1 baseOut (by decide)).trans (by wram_simp [a, b, hbase]))
      ((hs.1 one (by decide)).trans (by wram_simp [a, b]))
      ((hs.1 modulus (by decide)).trans (by wram_simp [a, b, hmod]))
      ((hs.1 degree (by decide)).trans (by wram_simp [a, b, hdeg])) ζ (row t)
      ((hs.1 rowB (by decide)).trans (by wram_simp [a, b, hscalar])) hi read
    refine ⟨u, hu, ⟨fun k hk => (hu.regs_eq (hpres k hk)).trans (hs.1 k hk), ?_, ?_⟩, huIndex⟩
    · intro r
      rw [huMem]
      by_cases he : r = t
      · subst r
        rw [Data.write_mem_self, ite_eq_left (by exact Nat.lt_succ_self _)]
      · have hne : r.val ≠ s.regs cursor := fun he' => he (Fin.ext he')
        rw [Data.write_mem_of_ne (by omega), hs.2.1]
        have hlt : r.val < s.regs cursor ↔ r.val < s.regs cursor + 1 := by omega
        simp only [hlt]
    · apply frame_words_trans hs.2.2
      intro addr ha
      rw [huMem]
      exact frame_words_of_write hi addr ha
  obtain ⟨y, hy, hyP, _⟩ := TreeMain.execBounded_loop_count P
    (fun _ hs => (hs.1 sizeC (by decide)).trans (by wram_simp [a, b, hsize])) hbody
    (x := b) (by wram_simp [b]; exact Nat.zero_le _) hstart
  have hrun : ExecBounded W L fieldSelectorProjectCode x y ((11 * stageFieldDegree j + 14) * C + 4) :=
    (ha.seq (hb.seq hy)).mono (by
      have he : b.regs cursor = 0 := by wram_simp [b]
      rw [he, Nat.sub_zero, Nat.mul_comm C]
      simp only [Nat.add_assoc, show 12 + 2 = (14 : ℕ) from rfl]
      omega)
  have hpres' : ∀ i : Fin 25, i.val < 7 ∨ i = 12 ∨ i = 18 ∨ i = 19 →
      fieldSelectorProjectCode.Preserves i := by decide
  exact ⟨y, hrun, fun t => (hyP.2.1 t).trans (ite_eq_left t.isLt), hyP.2.2,
    fun i hi => hrun.regs_eq (hpres' i hi)⟩

/-- Terminal scaling and projection commute with the subset coefficient transform. -/
theorem stageProjection_mul_cubeCoeff {X : Type} [DecidableEq X] {j : ℕ}
    (ζ : StageField j) (f : (X → F2) → StageField j) (t : Finset X) :
    stageProjection j (ζ * cubeCoeff f t) = cubeCoeff (fun x => stageProjection j (ζ * f x)) t := by
  let project := (stageProjection j).comp (LinearMap.mulLeft F2 ζ)
  change project (∑ u ∈ t.powerset, f (ind u)) =
    ∑ u ∈ t.powerset, project (f (ind u))
  exact map_sum project _ _

end DesignPIR.Lib.SummariesAlt
