import DesignPIR.Lib.TreeClient.ColexOrder
import DesignPIR.Lib.TwoBuild.Combinadic
import DesignPIR.Lib.Tables.TabulateLoops
import CslibFrontier.Computability.WordRAM.Call
import DesignPIR.Lib.TreeMain.BoundedCalls

/-! Merge the sparse position arrays of two monomials and rank their union. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Tables Finset
open scoped WordRAM

/-- Preserve a checked data instruction while imposing a bound on its memory access. -/
 theorem op_execBoundedExact {B : Basis} {r W L : ℕ} {o : Op B r} {x y : Data r}
    (h : Exec W (.op o) x y 1) (ha : o.BoundedAccess L x) :
    ExecBoundedExact W L (.op o) x y 1 := by
  cases h with
  | op h => exact .op ha h

/-- Pascal coefficients, stored with column stride `cap + 1`. -/
def PascalAt (N cap base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ p ≤ N, ∀ k ≤ cap, mem (base + p * (cap + 1) + k) = p.choose k

/-- Sparse dictionary rows start with their length followed by the sorted positions.
Each row occupies `cap + 1` words. -/
def SparseDictionaryAt {N A : ℕ} (cap base : ℕ) (dict : Fin A → Finset (Fin N))
    (mem : ℕ → ℕ) : Prop :=
  ∀ i, (dict i).card ≤ cap ∧
    mem (base + i.val * (cap + 1)) = (dict i).card ∧
    ∀ j < (dict i).card,
      mem (base + i.val * (cap + 1) + (j + 1)) = TreeClient.sortedMaskArray (dict i) j

/-- Positions of a union in increasing order, consuming a shared head in both lists. -/
def mergeUnion : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeUnion xs (y :: ys)
    else if y < x then y :: mergeUnion (x :: xs) ys
    else x :: mergeUnion xs ys
termination_by xs ys => xs.length + ys.length
decreasing_by
  all_goals simp
  omega

/-- The size offset and combinadic rank contributions starting at ordinal `s`. -/
def rankPositions (N : ℕ) (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => N.choose s + p.choose (s + 1) + rankPositions N (s + 1) ps

private abbrev leftPtr : Fin 18 := 0
private abbrev rightPtr : Fin 18 := 1
private abbrev leftLen : Fin 18 := 2
private abbrev rightLen : Fin 18 := 3
private abbrev ambient : Fin 18 := 4
private abbrev tableBase : Fin 18 := 5
private abbrev stride : Fin 18 := 6
private abbrev rank : Fin 18 := 7
private abbrev size : Fin 18 := 8
private abbrev one : Fin 18 := 9
private abbrev zero : Fin 18 := 10
private abbrev remaining : Fin 18 := 11
private abbrev leftHead : Fin 18 := 12
private abbrev rightHead : Fin 18 := 13
private abbrev selected : Fin 18 := 14
private abbrev addr : Fin 18 := 15
private abbrev coefficient : Fin 18 := 16
private abbrev lastRow : Fin 18 := 17

private def peekCode (ptr len dst : Fin 18) : Code Basis.standard 18 :=
  .branch (.lt zero len) (.op (.load dst ptr)) (.op (.copy dst ambient))

private def minHeadsCode : Code Basis.standard 18 :=
  .branch (.lt leftHead rightHead) (.op (.copy selected leftHead)) (.op (.copy selected rightHead))

private def rankContributionCode : Code Basis.standard 18 :=
  ram[
    addr ← lastRow + size; coefficient ← *addr; rank ← rank + coefficient;
    size ← size + one;
    addr ← selected * stride; addr ← tableBase + addr; addr ← addr + size;
    coefficient ← *addr; rank ← rank + coefficient
  ]

private def consumeHeadCode (ptr len head : Fin 18) : Code Basis.standard 18 :=
  .branch (.eq head selected) (ram[ptr ← ptr + one; len ← len - one]) (.op (.copy ptr ptr))

private def chooseHeadCode : Code Basis.standard 18 :=
  .seq (peekCode leftPtr leftLen leftHead) <|
    .seq (peekCode rightPtr rightLen rightHead) <|
    minHeadsCode

private def unionRankBody : Code Basis.standard 18 :=
  .seq chooseHeadCode <|
    .seq rankContributionCode <|
    .seq (consumeHeadCode leftPtr leftLen leftHead) <|
    .seq (consumeHeadCode rightPtr rightLen rightHead) <|
    .op (.bin .add remaining leftLen rightLen)

private def unionRankInit : Code Basis.standard 18 :=
  ram[
    one ← #1; zero ← #0; rank ← #0; size ← #0; remaining ← leftLen + rightLen;
    lastRow ← ambient * stride; lastRow ← tableBase + lastRow
  ]

/-- Rank the union of two sparse position lists. Registers 0–1 point to the first positions,
2–3 give their lengths, 4 is the ambient size, 5 is Pascal's base and 6 the Pascal stride.
Register 7 receives the size-then-colex rank. The inputs are read-only. -/
def unionRankCode : Code Basis.standard 18 :=
  .seq unionRankInit (.loop (.lt zero remaining) unionRankBody)

/-- Instruction allowance for a pair of sparse rows of the given lengths. -/
def unionRankTime (leftLength rightLength : ℕ) : ℕ :=
  29 * (leftLength + rightLength) + 9

private def afterHead (N p : ℕ) (xs : List ℕ) : List ℕ :=
  if xs.headD N = p then xs.tail else xs

@[simp] private theorem mergeUnion_nil_right (xs : List ℕ) : mergeUnion xs [] = xs := by
  cases xs <;> simp [mergeUnion]

private theorem mergeUnion_next (N : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, x < N) (hy : ∀ y ∈ ys, y < N)
    (hne : 0 < xs.length + ys.length) :
    let p := min (xs.headD N) (ys.headD N)
    mergeUnion xs ys = p :: mergeUnion (afterHead N p xs) (afterHead N p ys) := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at hne
    | cons y ys =>
      have h := hy y (by simp)
      simp [mergeUnion, afterHead, Nat.min_eq_right h.le, h.ne.symm]
  | cons x xs =>
    cases ys with
    | nil =>
      have h := hx x (by simp)
      simp [afterHead, Nat.min_eq_left h.le, h.ne.symm]
    | cons y ys =>
      rcases lt_trichotomy x y with h | rfl | h
      · simp [mergeUnion, afterHead, Nat.min_eq_left h.le, h, h.ne.symm]
      · simp [mergeUnion, afterHead]
      · simp [mergeUnion, afterHead, Nat.min_eq_right h.le, h, h.not_gt, h.ne.symm]

private theorem lt_of_mem_afterHead {N p x : ℕ} {xs : List ℕ}
    (h : ∀ a ∈ xs, a < N) (hx : x ∈ afterHead N p xs) : x < N := by
  apply h x
  unfold afterHead at hx
  split at hx
  · exact List.mem_of_mem_tail hx
  · exact hx

private theorem length_afterHead_le (N p : ℕ) (xs : List ℕ) :
    (afterHead N p xs).length ≤ xs.length := by
  unfold afterHead
  split
  · cases xs <;> simp
  · rfl

private theorem lengths_afterHead_lt (N : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, x < N) (hy : ∀ y ∈ ys, y < N)
    (hne : 0 < xs.length + ys.length) :
    let p := min (xs.headD N) (ys.headD N)
    (afterHead N p xs).length + (afterHead N p ys).length < xs.length + ys.length := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp at hne
    | cons y ys =>
      have h := hy y (by simp)
      simp [afterHead, Nat.min_eq_right h.le]
  | cons x xs =>
    cases ys with
    | nil =>
      have h := hx x (by simp)
      simp [afterHead, Nat.min_eq_left h.le]
    | cons y ys =>
      rcases lt_trichotomy x y with h | rfl | h
      · simp [afterHead, Nat.min_eq_left h.le, h.ne.symm]
      · simp [afterHead]
        omega
      · simp [afterHead, Nat.min_eq_right h.le, h.ne.symm]

private theorem peekCode_execBounded {W L N : ℕ} {ptr len dst : Fin 18}
    (x : Data 18) (xs : List ℕ) (hLen : x.regs len = xs.length)
    (hAmbient : x.regs ambient = N) (hZero : x.regs zero = 0)
    (hData : Block.HoldsList (x.regs ptr) xs x.mem) (hBelow : x.regs ptr + xs.length ≤ L) :
    ∃ y, ExecBounded W L (peekCode ptr len dst) x y 3 ∧
      y.regs dst = xs.headD N ∧ y.mem = x.mem := by
  unfold peekCode
  cases xs with
  | nil =>
    have hSkip : ¬ (Cond.lt zero len).Holds x := by rw [Cond.holds_lt, hZero, hLen]; simp
    refine ⟨x.set dst (x.regs ambient), ExecBounded.branch_neg hSkip ExecBounded.copy, ?_, rfl⟩
    rw [Data.set_regs_self, hAmbient]
    rfl
  | cons p ps =>
    have hMem := hData.get 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hMem
    have hPos : 0 < (p :: ps).length := by simp
    have hAddr : x.regs ptr < L := by omega
    have hRead : (Cond.lt zero len).Holds x := by rwa [Cond.holds_lt, hZero, hLen]
    refine ⟨x.set dst (x.mem (x.regs ptr)),
      (ExecBounded.branch_pos hRead (ExecBounded.load hAddr)).mono (by decide), ?_, rfl⟩
    rw [Data.set_regs_self, hMem]
    rfl

private theorem minHeadsCode_execWithin {W a b : ℕ} (x : Data 18)
    (ha : x.regs leftHead = a) (hb : x.regs rightHead = b) :
    ∃ y, ExecWithin W minHeadsCode x y 3 ∧ y.regs selected = min a b ∧ y.mem = x.mem := by
  apply WP.exists_execWithin
  unfold minHeadsCode
  by_cases h : a < b
  · wram_exec [ha, hb, h]
    wram_simp [ha, Nat.min_eq_left h.le]
  · wram_exec [ha, hb, h]
    wram_simp [hb, Nat.min_eq_right (Nat.le_of_not_gt h)]

private theorem chooseHeadCode_execBounded {W L N : ℕ} (x : Data 18) (xs ys : List ℕ)
    (hX : x.regs leftLen = xs.length) (hY : x.regs rightLen = ys.length)
    (hAmbient : x.regs ambient = N) (hZero : x.regs zero = 0)
    (hLeft : Block.HoldsList (x.regs leftPtr) xs x.mem)
    (hRight : Block.HoldsList (x.regs rightPtr) ys x.mem)
    (hLeftBelow : x.regs leftPtr + xs.length ≤ L) (hRightBelow : x.regs rightPtr + ys.length ≤ L) :
    ∃ y, ExecBounded W L chooseHeadCode x y 9 ∧ y.regs leftHead = xs.headD N ∧
      y.regs rightHead = ys.headD N ∧ y.regs selected = min (xs.headD N) (ys.headD N) ∧
      y.mem = x.mem := by
  obtain ⟨u, hu, huHead, huMem⟩ := peekCode_execBounded
    (W := W) (L := L) (ptr := leftPtr) (dst := leftHead) x xs hX hAmbient hZero hLeft hLeftBelow
  obtain ⟨v, hv, hvHead, hvMem⟩ := peekCode_execBounded
    (W := W) (L := L) (ptr := rightPtr) (dst := rightHead) u ys
      ((hu.regs_eq (by decide)).trans hY)
      ((hu.regs_eq (by decide)).trans hAmbient)
      ((hu.regs_eq (by decide)).trans hZero)
      (by rw [hu.regs_eq (reg := rightPtr) (by decide), huMem]; exact hRight)
      (by rwa [hu.regs_eq (reg := rightPtr) (by decide)])
  obtain ⟨y, he, hyMin, hyMem⟩ := minHeadsCode_execWithin (W := W) v
    ((hv.regs_eq (by decide)).trans huHead) hvHead
  exact ⟨y, hu.seq (hv.seq (ExecBounded.of_execWithin_regOnly (by decide) he)), (he.regs_eq (by decide)).trans ((hv.regs_eq (by decide)).trans huHead),
    (he.regs_eq (by decide)).trans hvHead, hyMin, hyMem.trans (hvMem.trans huMem)⟩

private theorem pascal_addr_lt (base : ℕ) {N cap p k : ℕ} (hp : p ≤ N) (hk : k ≤ cap) :
    base + p * (cap + 1) + k < base + (N + 1) * (cap + 1) := by
  have hm := Nat.mul_le_mul_right (cap + 1) hp
  rw [Nat.succ_mul]
  omega

private theorem rankContributionCode_execBounded {W L N cap base p s acc : ℕ}
    (x : Data 18) (hRow : x.regs lastRow = base + N * (cap + 1))
    (hBase : x.regs tableBase = base) (hStride : x.regs stride = cap + 1)
    (hSize : x.regs size = s) (hRank : x.regs rank = acc)
    (hPos : x.regs selected = p) (hOne : x.regs one = 1)
    (hP : p ≤ N) (hS : s + 1 ≤ cap)
    (hTable : PascalAt N cap base x.mem)
    (hEnd : Fits W (base + (N + 1) * (cap + 1)))
    (hResult : Fits W (acc + N.choose s + p.choose (s + 1)))
    (hBelow : base + (N + 1) * (cap + 1) ≤ L) :
    ∃ y, ExecBounded W L rankContributionCode x y 9 ∧ y.regs size = s + 1 ∧
      y.regs rank = acc + N.choose s + p.choose (s + 1) ∧ y.mem = x.mem := by
  have hS' : s ≤ cap := (Nat.le_succ s).trans hS
  have hReadN := hTable N le_rfl s hS'
  have hReadP := hTable p hP (s + 1) hS
  have hNBound := pascal_addr_lt base (le_refl N) hS'
  have hPBound := pascal_addr_lt base hP hS
  have hNAddr := hEnd.of_le hNBound.le
  have hPAddr := hEnd.of_le hPBound.le
  have hNBelow := hNBound.trans_le hBelow
  have hPBelow := hPBound.trans_le hBelow
  have hPRow := hPAddr.of_le (Nat.le_add_right _ _)
  have hPMul := hPRow.of_le (Nat.le_add_left _ _)
  have hInc := hPAddr.of_le (Nat.le_add_left _ _)
  have hSum := hResult.of_le (Nat.le_add_right _ _)
  unfold rankContributionCode
  refine ⟨?next, ?execute, ?post⟩
  case execute =>
    refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step2)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step3)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step4)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step5)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step6)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step7)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step8)
        (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_)))))))))).mono (by decide)
    all_goals try first
      | (wram_exec [hRow, hBase, hStride, hSize, hRank, hPos, hOne, hReadN, hReadP, hNAddr, hPAddr, hPRow, hPMul,
          hInc, hSum, hResult, hNBelow, hPBelow]; rfl)
      | exact True.intro
      | (simp only [Op.BoundedAccess]; assumption)
  case post => wram_simp [hSize, hRank, hOne, hReadN, hReadP, hRow, hBase, hStride, hPos]

private theorem holdsList_cons_tail {a b : ℕ} {xs : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList a (b :: xs) mem) : Block.HoldsList (a + 1) xs mem := by
  intro i
  change mem (a + 1 + i.val) = xs[i]
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h.get (i.val + 1) (Nat.succ_lt_succ i.isLt)

private theorem consumeHeadCode_execWithin {W N p : ℕ} {ptr len head : Fin 18}
    (x : Data 18) (xs : List ℕ) (hp : p < N)
    (hDistinct : len ≠ ptr) (hPtrOne : ptr ≠ one)
    (hHead : x.regs head = xs.headD N) (hSelected : x.regs selected = p)
    (hLen : x.regs len = xs.length) (hOne : x.regs one = 1)
    (hData : Block.HoldsList (x.regs ptr) xs x.mem)
    (hFit : Fits W (x.regs ptr + xs.length)) :
    ∃ y, ExecWithin W (consumeHeadCode ptr len head) x y 4 ∧
      y.regs len = (afterHead N p xs).length ∧
      Fits W (y.regs ptr + (afterHead N p xs).length) ∧
      Block.HoldsList (y.regs ptr) (afterHead N p xs) y.mem ∧ y.mem = x.mem ∧
      y.regs ptr + (afterHead N p xs).length = x.regs ptr + xs.length := by
  by_cases he : xs.headD N = p
  · cases xs with
    | nil => exact False.elim ((ne_of_gt hp) he)
    | cons a as =>
      have hStep : Fits W (x.regs ptr + 1) := hFit.of_le (by simp)
      have hLenFit : Fits W as.length := hFit.of_le (by simp; omega)
      have hSub : Fits W ((a :: as).length - 1) := by simpa using hLenFit
      have hRest : afterHead N p (a :: as) = as := by rw [afterHead, ite_eq_left he]; rfl
      apply WP.exists_execWithin
      unfold consumeHeadCode
      wram_exec [hOne, hHead, hSelected, he, hLen, hDistinct, hPtrOne, hStep, hSub]
      wram_simp [hLen, hOne, hDistinct, Ne.symm hDistinct, hPtrOne, hRest, List.length_cons, Nat.add_sub_cancel]
      exact ⟨by simpa [Nat.add_assoc, Nat.add_comm 1] using hFit, holdsList_cons_tail hData, by omega⟩
  · have hRest : afterHead N p xs = xs := ite_eq_right he
    apply WP.exists_execWithin
    unfold consumeHeadCode
    wram_exec [hHead, hSelected, he]
    wram_simp [hLen, hDistinct, hRest, hFit, hData]

private theorem min_head_lt (N : ℕ) (xs ys : List ℕ)
    (hx : ∀ x ∈ xs, x < N) (hy : ∀ y ∈ ys, y < N)
    (hne : 0 < xs.length + ys.length) :
    min (xs.headD N) (ys.headD N) < N := by
  cases xs with
  | cons x xs => exact (min_le_left ..).trans_lt (hx x (by simp))
  | nil =>
    cases ys with
    | nil => simp at hne
    | cons y ys => exact (min_le_right ..).trans_lt (hy y (by simp))

private structure RankState (W L N cap base : ℕ) (xs ys : List ℕ) (s acc : ℕ)
    (x : Data 18) : Prop where
  ambient_reg : x.regs ambient = N
  base_reg : x.regs tableBase = base
  stride_reg : x.regs stride = cap + 1
  row_reg : x.regs lastRow = base + N * (cap + 1)
  one_reg : x.regs one = 1
  zero_reg : x.regs zero = 0
  size_reg : x.regs size = s
  rank_reg : x.regs rank = acc
  remaining_reg : x.regs remaining = xs.length + ys.length
  left_length : x.regs leftLen = xs.length
  right_length : x.regs rightLen = ys.length
  left_fit : Fits W (x.regs leftPtr + xs.length)
  right_fit : Fits W (x.regs rightPtr + ys.length)
  left_below : x.regs leftPtr + xs.length ≤ L
  right_below : x.regs rightPtr + ys.length ≤ L
  left_mem : Block.HoldsList (x.regs leftPtr) xs x.mem
  right_mem : Block.HoldsList (x.regs rightPtr) ys x.mem

private theorem unionRankBody_execBounded {W L N cap base s acc : ℕ} {xs ys : List ℕ}
    {x : Data 18} (h : RankState W L N cap base xs ys s acc x)
    (hTable : PascalAt N cap base x.mem) (hEnd : Fits W (base + (N + 1) * (cap + 1)))
    (hCount : Fits W (xs.length + ys.length)) (hNextSize : s + 1 ≤ cap)
    (hp : min (xs.headD N) (ys.headD N) < N)
    (hBelow : base + (N + 1) * (cap + 1) ≤ L)
    (hNextRank : Fits W (acc + N.choose s + (min (xs.headD N) (ys.headD N)).choose (s + 1))) :
    let p := min (xs.headD N) (ys.headD N)
    ∃ y, ExecBounded W L unionRankBody x y 27 ∧
      RankState W L N cap base (afterHead N p xs) (afterHead N p ys) (s + 1)
        (acc + N.choose s + p.choose (s + 1)) y ∧ y.mem = x.mem := by
  let p := min (xs.headD N) (ys.headD N)
  obtain ⟨u, hu, huLeftHead, huRightHead, huP, huMem⟩ :=
    chooseHeadCode_execBounded (W := W) (L := L) x xs ys h.left_length h.right_length h.ambient_reg
      h.zero_reg h.left_mem h.right_mem h.left_below h.right_below
  obtain ⟨v, hv, hvSize, hvRank, hvMem⟩ :=
    rankContributionCode_execBounded u
      ((hu.regs_eq (by decide)).trans h.row_reg) ((hu.regs_eq (by decide)).trans h.base_reg)
      ((hu.regs_eq (by decide)).trans h.stride_reg) ((hu.regs_eq (by decide)).trans h.size_reg)
      ((hu.regs_eq (by decide)).trans h.rank_reg) huP ((hu.regs_eq (by decide)).trans h.one_reg)
      hp.le hNextSize (huMem.symm ▸ hTable) hEnd hNextRank hBelow
  have hvLeftPtr : v.regs leftPtr = x.regs leftPtr := (hu.seq hv).regs_eq (by decide)
  have hvRightPtr : v.regs rightPtr = x.regs rightPtr := (hu.seq hv).regs_eq (by decide)
  have hvLeftLen : v.regs leftLen = xs.length := ((hu.seq hv).regs_eq (by decide)).trans h.left_length
  have hvRightLen : v.regs rightLen = ys.length := ((hu.seq hv).regs_eq (by decide)).trans h.right_length
  have hvOne : v.regs one = 1 := ((hu.seq hv).regs_eq (by decide)).trans h.one_reg
  have hvP : v.regs selected = p := (hv.regs_eq (by decide)).trans huP
  have hvMem' := hvMem.trans huMem
  obtain ⟨z, hz, hzLeftLen, hzLeftFit, hzLeftMem, hzMem, hzLeftEnd⟩ :=
    consumeHeadCode_execWithin (W := W) (ptr := leftPtr) v xs hp (by decide) (by decide)
      ((hv.regs_eq (reg := leftHead) (by decide)).trans huLeftHead)
      hvP hvLeftLen hvOne
      (by rw [hvLeftPtr, hvMem']; exact h.left_mem) (by rw [hvLeftPtr]; exact h.left_fit)
  have hzRightPtr : z.regs rightPtr = x.regs rightPtr :=
    (hz.regs_eq (by decide)).trans hvRightPtr
  have hzMem' := hzMem.trans hvMem'
  obtain ⟨t, ht, htRightLen, htRightFit, htRightMem, htMem, htRightEnd⟩ :=
    consumeHeadCode_execWithin (W := W) (ptr := rightPtr) z ys hp (by decide) (by decide)
      ((hz.regs_eq (i := rightHead) (by decide)).trans
        ((hv.regs_eq (by decide)).trans huRightHead))
      ((hz.regs_eq (by decide)).trans hvP) ((hz.regs_eq (by decide)).trans hvRightLen)
      ((hz.regs_eq (by decide)).trans hvOne)
      (by rw [hzRightPtr, hzMem']; exact h.right_mem) (by rw [hzRightPtr]; exact h.right_fit)
  have htLeftLen : t.regs leftLen = (afterHead N p xs).length :=
    (ht.regs_eq (by decide)).trans hzLeftLen
  have hCount' : Fits W (t.regs leftLen + t.regs rightLen) := by
    rw [htLeftLen, htRightLen]
    exact hCount.of_le (Nat.add_le_add (length_afterHead_le N p xs) (length_afterHead_le N p ys))
  let y := t.set remaining (t.regs leftLen + t.regs rightLen)
  have hSet : ExecWithin (B := Basis.standard) W
      (.op (.bin .add remaining leftLen rightLen)) t y 1 :=
    (Exec.bin (show Fits W (BinOp.add.eval (t.regs leftLen) (t.regs rightLen)) from hCount')).within
  have hExec : ExecBounded W L unionRankBody x y 27 := hu.seq (hv.seq
    ((ExecBounded.of_execWithin_regOnly (by decide) hz).seq
      ((ExecBounded.of_execWithin_regOnly (by decide) ht).seq
        (ExecBounded.of_execWithin_regOnly (by decide) hSet))))
  have hAfterRank := hz.seq (ht.seq hSet)
  have hyLeftPtr : y.regs leftPtr = z.regs leftPtr := (ht.seq hSet).regs_eq (by decide)
  have hyRightPtr : y.regs rightPtr = t.regs rightPtr := hSet.regs_eq (by decide)
  have hyMemT : y.mem = t.mem := rfl
  refine ⟨y, hExec, ⟨(hExec.regs_eq (by decide)).trans h.ambient_reg,
    (hExec.regs_eq (by decide)).trans h.base_reg, (hExec.regs_eq (by decide)).trans h.stride_reg,
    (hExec.regs_eq (by decide)).trans h.row_reg, (hExec.regs_eq (by decide)).trans h.one_reg,
    (hExec.regs_eq (by decide)).trans h.zero_reg, (hAfterRank.regs_eq (by decide)).trans hvSize,
    (hAfterRank.regs_eq (by decide)).trans hvRank, ?_,
    (hSet.regs_eq (by decide)).trans htLeftLen, (hSet.regs_eq (by decide)).trans htRightLen,
    hyLeftPtr.symm ▸ hzLeftFit, hyRightPtr.symm ▸ htRightFit, ?_, ?_,
    ?_, ?_⟩, (hyMemT.trans htMem).trans hzMem'⟩
  · change (t.set remaining (t.regs leftLen + t.regs rightLen)).regs remaining = _
    rw [Data.set_regs, Function.update_self, htLeftLen, htRightLen]
  · rw [hyLeftPtr, hzLeftEnd, hvLeftPtr]
    exact h.left_below
  · rw [hyRightPtr, htRightEnd, hzRightPtr]
    exact h.right_below
  · rw [hyLeftPtr, hyMemT, htMem]
    exact hzLeftMem
  · rwa [hyRightPtr, hyMemT]

private theorem unionRankLoop_execBounded {W L N cap base : ℕ} (xs ys : List ℕ)
    (s acc : ℕ) (x : Data 18) (h : RankState W L N cap base xs ys s acc x)
    (hx : ∀ p ∈ xs, p < N) (hy : ∀ p ∈ ys, p < N)
    (hTable : PascalAt N cap base x.mem)
    (hEnd : Fits W (base + (N + 1) * (cap + 1))) (hCount : Fits W (xs.length + ys.length))
    (hCap : s + (mergeUnion xs ys).length ≤ cap)
    (hFit : Fits W (acc + rankPositions N s (mergeUnion xs ys)))
    (hBelow : base + (N + 1) * (cap + 1) ≤ L) :
    ∃ y, ExecBounded W L (.loop (.lt zero remaining) unionRankBody) x y
        (29 * (xs.length + ys.length) + 2) ∧
      y.regs rank = acc + rankPositions N s (mergeUnion xs ys) ∧ y.mem = x.mem := by
  by_cases hne : 0 < xs.length + ys.length
  · let p := min (xs.headD N) (ys.headD N)
    let a := afterHead N p xs
    let b := afterHead N p ys
    let next := acc + N.choose s + p.choose (s + 1)
    have hMerge : mergeUnion xs ys = p :: mergeUnion a b := mergeUnion_next N xs ys hx hy hne
    have hRank : acc + rankPositions N s (mergeUnion xs ys) =
        next + rankPositions N (s + 1) (mergeUnion a b) := by
      rw [hMerge, rankPositions, ← Nat.add_assoc, ← Nat.add_assoc]
    have hFit' : Fits W (next + rankPositions N (s + 1) (mergeUnion a b)) := hRank ▸ hFit
    have hCap' : s + 1 + (mergeUnion a b).length ≤ cap := by
      rw [hMerge, List.length_cons] at hCap
      omega
    obtain ⟨u, hu, huState, huMem⟩ := unionRankBody_execBounded h hTable hEnd hCount
      ((Nat.le_add_right ..).trans hCap') (min_head_lt N xs ys hx hy hne) hBelow
      (hFit'.of_le (Nat.le_add_right ..))
    have hDecrease : a.length + b.length < xs.length + ys.length :=
      lengths_afterHead_lt N xs ys hx hy hne
    obtain ⟨y, he, hRankY, hMemY⟩ := unionRankLoop_execBounded a b (s + 1) next u huState
      (fun _ hp => lt_of_mem_afterHead hx hp) (fun _ hp => lt_of_mem_afterHead hy hp)
      (huMem.symm ▸ hTable) hEnd (hCount.of_le hDecrease.le) hCap' hFit' hBelow
    have hc : (Cond.lt zero remaining).Holds x := by
      change x.regs zero < x.regs remaining
      rwa [h.zero_reg, h.remaining_reg]
    exact ⟨y, (ExecBounded.loop_iter hc hu he).mono (by omega), hRankY.trans hRank.symm,
      hMemY.trans huMem⟩
  · have hXNil : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hYNil : ys = [] := List.length_eq_zero_iff.mp (by omega)
    have hc : ¬ (Cond.lt zero remaining).Holds x := by
      change ¬ x.regs zero < x.regs remaining
      rwa [h.zero_reg, h.remaining_reg]
    refine ⟨x, (ExecBounded.loop_exit hc).mono (Nat.le_add_left ..), ?_, rfl⟩
    simpa [hXNil, hYNil, mergeUnion, rankPositions] using h.rank_reg
termination_by xs.length + ys.length
decreasing_by exact hDecrease

private theorem unionRankInit_execWithin {W L N cap base : ℕ} (xs ys : List ℕ) (x : Data 18)
    (hW : 0 < W)
    (hX : x.regs leftLen = xs.length) (hY : x.regs rightLen = ys.length)
    (hN : x.regs ambient = N) (hBase : x.regs tableBase = base) (hStride : x.regs stride = cap + 1)
    (hLeft : Block.HoldsList (x.regs leftPtr) xs x.mem)
    (hRight : Block.HoldsList (x.regs rightPtr) ys x.mem)
    (hLeftFit : Fits W (x.regs leftPtr + xs.length))
    (hRightFit : Fits W (x.regs rightPtr + ys.length))
    (hCount : Fits W (xs.length + ys.length))
    (hEnd : Fits W (base + (N + 1) * (cap + 1)))
    (hLeftBelow : x.regs leftPtr + xs.length ≤ L) (hRightBelow : x.regs rightPtr + ys.length ≤ L) :
    ∃ y, ExecWithin W unionRankInit x y 7 ∧ RankState W L N cap base xs ys 0 0 y ∧
      y.mem = x.mem := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  have hRow : Fits W (base + N * (cap + 1)) := hEnd.of_le
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ N)) _)
  have hMul : Fits W (N * (cap + 1)) := hRow.of_le (Nat.le_add_left ..)
  apply WP.exists_execWithin
  unfold unionRankInit
  wram_exec [hOne, hX, hY, hN, hBase, hStride, hCount, hRow, hMul]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
    wram_simp [hX, hY, hN, hBase, hStride, hLeft, hRight, hLeftFit, hRightFit, hLeftBelow, hRightBelow]

/-- Execute the read-only merge and accumulate rank contributions as positions are read.
The caller supplies the Pascal table, the two initialized list segments and the word-fit bounds. -/
theorem unionRankCode_execBounded {W L N cap base : ℕ} (xs ys : List ℕ) (x : Data 18)
    (hW : 0 < W) (hX : x.regs 2 = xs.length) (hY : x.regs 3 = ys.length)
    (hN : x.regs 4 = N) (hBase : x.regs 5 = base) (hStride : x.regs 6 = cap + 1)
    (hLeft : Block.HoldsList (x.regs 0) xs x.mem) (hRight : Block.HoldsList (x.regs 1) ys x.mem)
    (hx : ∀ p ∈ xs, p < N) (hy : ∀ p ∈ ys, p < N)
    (hTable : PascalAt N cap base x.mem)
    (hLeftFit : Fits W (x.regs 0 + xs.length)) (hRightFit : Fits W (x.regs 1 + ys.length))
    (hCount : Fits W (xs.length + ys.length)) (hEnd : Fits W (base + (N + 1) * (cap + 1)))
    (hCap : (mergeUnion xs ys).length ≤ cap)
    (hFit : Fits W (rankPositions N 0 (mergeUnion xs ys)))
    (hLeftBelow : x.regs 0 + xs.length ≤ L) (hRightBelow : x.regs 1 + ys.length ≤ L)
    (hBelow : base + (N + 1) * (cap + 1) ≤ L) :
    ∃ y, ExecBounded W L unionRankCode x y (unionRankTime xs.length ys.length) ∧
      y.regs 7 = rankPositions N 0 (mergeUnion xs ys) ∧ y.mem = x.mem := by
  obtain ⟨u, hu, hState, huMem⟩ := unionRankInit_execWithin xs ys x hW hX hY hN hBase hStride
    hLeft hRight hLeftFit hRightFit hCount hEnd hLeftBelow hRightBelow
  obtain ⟨y, he, hyRank, hyMem⟩ := unionRankLoop_execBounded xs ys 0 0 u hState hx hy
    (huMem.symm ▸ hTable) hEnd hCount (by simpa using hCap) (by simpa using hFit) hBelow
  exact ⟨y, ((ExecBounded.of_execWithin_regOnly (by decide) hu).seq he).mono (by unfold unionRankTime; omega),
    by simpa using hyRank, hyMem.trans huMem⟩

/-- Execute the union rank routine with ordinary word-RAM semantics. -/
theorem unionRankCode_execWithin {W N cap base : ℕ} (xs ys : List ℕ) (x : Data 18)
    (hW : 0 < W) (hX : x.regs 2 = xs.length) (hY : x.regs 3 = ys.length)
    (hN : x.regs 4 = N) (hBase : x.regs 5 = base) (hStride : x.regs 6 = cap + 1)
    (hLeft : Block.HoldsList (x.regs 0) xs x.mem) (hRight : Block.HoldsList (x.regs 1) ys x.mem)
    (hx : ∀ p ∈ xs, p < N) (hy : ∀ p ∈ ys, p < N)
    (hTable : PascalAt N cap base x.mem)
    (hLeftFit : Fits W (x.regs 0 + xs.length)) (hRightFit : Fits W (x.regs 1 + ys.length))
    (hCount : Fits W (xs.length + ys.length)) (hEnd : Fits W (base + (N + 1) * (cap + 1)))
    (hCap : (mergeUnion xs ys).length ≤ cap)
    (hFit : Fits W (rankPositions N 0 (mergeUnion xs ys))) :
    ∃ y, ExecWithin W unionRankCode x y (unionRankTime xs.length ys.length) ∧
      y.regs 7 = rankPositions N 0 (mergeUnion xs ys) ∧ y.mem = x.mem := by
  obtain ⟨y, hRun, hPost⟩ := unionRankCode_execBounded xs ys x hW hX hY hN hBase hStride
    hLeft hRight hx hy hTable hLeftFit hRightFit hCount hEnd hCap hFit hLeftFit.le hRightFit.le hEnd.le
  exact ⟨y, hRun.toExecWithin, hPost⟩

private theorem mem_mergeUnion {a : ℕ} {xs ys : List ℕ} :
    a ∈ mergeUnion xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  fun_induction mergeUnion xs ys <;> simp_all only [List.mem_cons, List.not_mem_nil, false_or, or_false]
  all_goals try tauto
  rename_i x xs y ys hxy hyx ih
  have he : x = y := by omega
  subst y
  tauto

private theorem pairwise_mergeUnion {xs ys : List ℕ} (hx : xs.Pairwise (· < ·))
    (hy : ys.Pairwise (· < ·)) : (mergeUnion xs ys).Pairwise (· < ·) := by
  fun_induction mergeUnion xs ys
  · exact hy
  · exact hx
  all_goals simp only [List.pairwise_cons] at hx hy ⊢
  · rename_i x xs y ys hxy ih
    refine ⟨fun a ha => ?_, ih hx.2 (List.pairwise_cons.mpr hy)⟩
    rcases mem_mergeUnion.mp ha with ha | ha
    · exact hx.1 a ha
    · rcases List.mem_cons.mp ha with h | h
      · exact h ▸ hxy
      · exact hxy.trans (hy.1 a h)
  · rename_i x xs y ys hxy hyx ih
    refine ⟨fun a ha => ?_, ih (List.pairwise_cons.mpr hx) hy.2⟩
    rcases mem_mergeUnion.mp ha with ha | ha
    · rcases List.mem_cons.mp ha with h | h
      · exact h ▸ hyx
      · exact hyx.trans (hx.1 a h)
    · exact hy.1 a ha
  · rename_i x xs y ys hxy hyx ih
    have he : x = y := by omega
    refine ⟨fun a ha => ?_, ih hx.2 hy.2⟩
    exact (mem_mergeUnion.mp ha).elim (hx.1 a) (he ▸ hy.1 a)

/-- Sorted zero-based positions used by the sparse dictionary rows. -/
noncomputable def sparsePositions {N : ℕ} (s : Finset (Fin N)) : List ℕ :=
  List.ofFn fun i : Fin s.card => (s.orderEmbOfFin rfl i).val

@[simp] theorem sparsePositions_length {N : ℕ} (s : Finset (Fin N)) :
    (sparsePositions s).length = s.card := by simp [sparsePositions]

private theorem sparsePositions_get {N : ℕ} (s : Finset (Fin N)) (i : ℕ)
    (hi : i < (sparsePositions s).length) :
    (sparsePositions s)[i] = TreeClient.sortedMaskArray s i := by
  have hi' : i < s.card := by simpa using hi
  simp [sparsePositions, TreeClient.sortedMaskArray, hi']

private theorem mem_sparsePositions {N a : ℕ} {s : Finset (Fin N)} :
    a ∈ sparsePositions s ↔ a ∈ s.image Fin.val := by
  simp only [sparsePositions, List.mem_ofFn, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨s.orderEmbOfFin rfl i, s.orderEmbOfFin_mem rfl i, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    let j := (s.orderIsoOfFin rfl).symm ⟨i, hi⟩
    exact ⟨j, congrArg (fun x : s => x.val.val)
      ((s.orderIsoOfFin rfl).apply_symm_apply ⟨i, hi⟩)⟩

private theorem pairwise_sparsePositions {N : ℕ} (s : Finset (Fin N)) :
    (sparsePositions s).Pairwise (· < ·) := by
  rw [sparsePositions, List.pairwise_ofFn]
  intro i j hij
  exact (s.orderEmbOfFin rfl).strictMono hij

/-- The sparse merge lists exactly the sorted positions in the union. -/
theorem mergeUnion_sparsePositions {N : ℕ} (s t : Finset (Fin N)) :
    mergeUnion (sparsePositions s) (sparsePositions t) = sparsePositions (s ∪ t) := by
  apply List.Pairwise.eq_of_mem_iff
    (pairwise_mergeUnion (pairwise_sparsePositions s) (pairwise_sparsePositions t))
    (pairwise_sparsePositions (s ∪ t))
  intro a
  simp only [mem_mergeUnion, mem_sparsePositions, image_union, mem_union]

private theorem rankPositions_eq_sum (N s : ℕ) (ps : List ℕ) :
    rankPositions N s ps =
      ∑ i : Fin ps.length, (N.choose (s + i.val) + ps[i].choose (s + i.val + 1)) := by
  induction ps generalizing s with
  | nil => simp [rankPositions]
  | cons p ps ih =>
    rw [rankPositions, ih]
    let f (i : Fin (ps.length + 1)) := N.choose (s + i.val) + (p :: ps)[i].choose (s + i.val + 1)
    change _ = ∑ i, f i
    rw [Fin.sum_univ_succ f]
    simp [f, Nat.add_assoc, Nat.add_comm 1]

private theorem rankPositions_sparsePositions {N : ℕ} (s : Finset (Fin N)) :
    rankPositions N 0 (sparsePositions s) =
      (∑ k ∈ range s.card, N.choose k) +
        ∑ i : Fin s.card, (s.orderEmbOfFin rfl i).val.choose (i.val + 1) := by
  rw [rankPositions_eq_sum, sum_add_distrib]
  simp only [Nat.zero_add]
  congr 1
  · rw [Fin.sum_univ_eq_sum_range (fun k => N.choose k), sparsePositions_length]
  · refine Fintype.sum_equiv (finCongr (sparsePositions_length s)) _ _ ?_
    intro i
    change (sparsePositions s)[i.val].choose (i.val + 1) = _
    rw [sparsePositions_get s i.val i.isLt]
    have hi : i.val < s.card := by simpa using i.isLt
    simp only [TreeClient.sortedMaskArray, hi, dite_true]
    have he : (⟨i.val, hi⟩ : Fin s.card) = (finCongr (sparsePositions_length s)) i := Fin.ext rfl
    rw [he]
    rfl

private theorem card_lower_fin {n : ℕ} (i : Fin n) :
    Fintype.card {j : Fin n // j < i} = i.val := by
  rw [Fintype.card_subtype]
  have h : (univ.filter fun j : Fin n => j < i) = Iio i := by ext; simp
  rw [h, Fin.card_Iio]

private theorem strictMono_equiv_fin_val {n m : ℕ} (f : Fin n ≃ Fin m) (hf : StrictMono f)
    (i : Fin n) : (f i).val = i.val := by
  have h := Fintype.card_congr (f.subtypeEquiv (p := fun j => j < i)
    (q := fun j => j < f i) fun j => hf.lt_iff_lt.symm)
  rw [card_lower_fin, card_lower_fin] at h
  exact h.symm

private theorem unitWordCode_val {N : ℕ} (letterCode : Unit ≃ Fin (Fintype.card Unit))
    (s : Finset (Fin N)) (u : s → Unit) : (TwoBuild.wordCode letterCode s u).val = 0 := by
  have h := (TwoBuild.wordCode letterCode s u).isLt
  have h' : (TwoBuild.wordCode letterCode s u).val < 1 := by
    simpa only [Fintype.card_unit, one_pow] using h
  omega

/-- The size-then-colex coordinate has the combinadic value used by the rank routine. -/
theorem maskCoord_val_eq_rankPositions {N e cap : ℕ} (s : MaskCoordinate (Fin N) e cap) :
    (TreeClient.maskCoord N e cap s).val = rankPositions N 0 (sparsePositions s.val) := by
  let D := cappedDictionary (X := Fin N) (e * cap)
  let letterCode : Unit ≃ Fin (Fintype.card Unit) := Fintype.equivFin Unit
  let pack : MaskCoordinate (Fin N) e cap ≃ TableCoordinate Unit D :=
    { toFun := fun t => ⟨⟨t.val, mem_filter.mpr ⟨mem_univ _, t.property⟩⟩, fun _ => ()⟩
      invFun := fun t => ⟨t.1.val, (mem_filter.mp t.1.property).2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨t, w⟩
        have h : (fun _ : t.val => ()) = w := Subsingleton.elim _ _
        cases h
        rfl }
  let l := TreeClient.maskCoord N e cap
  let r := pack.trans (TwoBuild.tableCoord D letterCode)
  have hOrder (a b : MaskCoordinate (Fin N) e cap) : l a < l b ↔ r a < r b := by
    rw [show l a < l b ↔ _ from TreeClient.maskCoord_lt_maskCoord_iff a b]
    change _ ↔ TwoBuild.tableCoord D letterCode (pack a) < TwoBuild.tableCoord D letterCode (pack b)
    rw [TwoBuild.tableCoord_lt_tableCoord_iff, TwoBuild.tableKey_lt_iff, unitWordCode_val, unitWordCode_val]
    simp [TwoBuild.setBefore, pack]
  have hMono : StrictMono (l.symm.trans r) := by
    intro a b hab
    apply (hOrder (l.symm a) (l.symm b)).mp
    simpa using hab
  have hRank : (r s).val = (l s).val := by
    simpa using strictMono_equiv_fin_val (l.symm.trans r) hMono (l s)
  rw [show (TreeClient.maskCoord N e cap s).val = (l s).val from rfl, ← hRank]
  change (TwoBuild.tableCoord D letterCode (pack s)).val = _
  rw [TwoBuild.tableCoord_capped_combinadic]
  have hWord := unitWordCode_val letterCode s.val (fun _ => ())
  simpa [pack, rankPositions_sparsePositions] using hWord

/-- Canonical output dictionary ordinals for a row-major grid of unions. -/
noncomputable def unionGridRank {N A B cap : ℕ} (a : Fin A → Finset (Fin N))
    (b : Fin B → Finset (Fin N)) (hCap : ∀ u v, (a u ∪ b v).card ≤ cap)
    (i : Fin (A * B)) : Fin (TreeClient.maskLength N cap) :=
  let uv := finProdFinEquiv.symm i
  Fin.cast (by rw [one_mul]) (TreeClient.maskCoord N 1 cap
    ⟨a uv.1 ∪ b uv.2, by simpa only [one_mul] using hCap uv.1 uv.2⟩)

/-- The size-then-colex dictionary itself, indexed by its zero-based ordinal. -/
noncomputable def sparseMaskDictionary (N cap : ℕ) :
    Fin (TreeClient.maskLength N cap) ↪ Finset (Fin N) where
  toFun i := ((TreeClient.maskCoord N 1 cap).symm (Fin.cast (by rw [one_mul]) i)).val
  inj' := by
    intro i j h
    exact Fin.cast_injective _ ((TreeClient.maskCoord N 1 cap).symm.injective (Subtype.ext h))

/-- Every row of the canonical sparse dictionary meets its cardinality cap. -/
theorem sparseMaskDictionary_card_le (N cap : ℕ) (i : Fin (TreeClient.maskLength N cap)) :
    (sparseMaskDictionary N cap i).card ≤ cap := by
  let s := (TreeClient.maskCoord N 1 cap).symm (Fin.cast (by rw [one_mul]) i)
  change s.val.card ≤ cap
  simpa only [one_mul] using s.property

/-- The rank grid resolves to each pair's union in the canonical output dictionary. -/
theorem sparseMaskDictionary_unionGridRank {N A B cap : ℕ} (a : Fin A → Finset (Fin N))
    (b : Fin B → Finset (Fin N)) (hCap : ∀ u v, (a u ∪ b v).card ≤ cap)
    (u : Fin A) (v : Fin B) :
    sparseMaskDictionary N cap (unionGridRank a b hCap (finProdFinEquiv (u, v))) = a u ∪ b v := by
  change ((TreeClient.maskCoord N 1 cap).symm
    (Fin.cast (by rw [one_mul]) (unionGridRank a b hCap (finProdFinEquiv (u, v))))).val = _
  simp [unionGridRank]

private theorem unionGridRank_val {N A B cap : ℕ} (a : Fin A → Finset (Fin N))
    (b : Fin B → Finset (Fin N)) (hCap : ∀ u v, (a u ∪ b v).card ≤ cap)
    (i : Fin (A * B)) :
    (unionGridRank a b hCap i).val = rankPositions N 0
      (mergeUnion (sparsePositions (a (finProdFinEquiv.symm i).1))
        (sparsePositions (b (finProdFinEquiv.symm i).2))) := by
  rw [mergeUnion_sparsePositions]
  exact maskCoord_val_eq_rankPositions _

private abbrev gridAmbient : Fin 29 := 4
private abbrev gridTable : Fin 29 := 5
private abbrev gridTableStride : Fin 29 := 6
private abbrev gridLeftBase : Fin 29 := 18
private abbrev gridRightBase : Fin 29 := 19
private abbrev gridLeftStride : Fin 29 := 20
private abbrev gridRightStride : Fin 29 := 21
private abbrev gridLeftSize : Fin 29 := 22
private abbrev gridRightSize : Fin 29 := 23
private abbrev gridOut : Fin 29 := 24
private abbrev gridLimit : Fin 29 := 25
private abbrev gridCursor : Fin 29 := 26
private abbrev gridOne : Fin 29 := 27
private abbrev gridAddr : Fin 29 := 28

private def loadGridPair : Code Basis.standard 29 :=
  let aPtr : Fin 29 := 0
  let bPtr : Fin 29 := 1
  let aLen : Fin 29 := 2
  let bLen : Fin 29 := 3
  ram[
    aPtr ← gridCursor / gridRightSize; aPtr ← aPtr * gridLeftStride;
    aPtr ← gridLeftBase + aPtr; aLen ← *aPtr; aPtr ← aPtr + gridOne;
    bPtr ← gridCursor % gridRightSize; bPtr ← bPtr * gridRightStride;
    bPtr ← gridRightBase + bPtr; bLen ← *bPtr; bPtr ← bPtr + gridOne
  ]

private def gridRankBank : Fin 18 → Fin 29 := Fin.castLE (by decide)

private def storeGridRank : Code Basis.standard 29 :=
  let value : Fin 29 := 7
  ram[
    gridAddr ← gridOut + gridCursor; *gridAddr ← value; gridCursor ← gridCursor + gridOne
  ]

private def rankGridBody : Code Basis.standard 29 :=
  .seq loadGridPair <| .seq (unionRankCode.rename gridRankBank) storeGridRank

private def rankGridInit : Code Basis.standard 29 :=
  ram[gridLimit ← gridLeftSize * gridRightSize; gridCursor ← #0; gridOne ← #1]

/-- Emit the ranks of all pairs in row-major order. Registers 4–6 hold the ambient size,
Pascal base and stride. Registers 18–24 hold the two dictionary bases, their strides and
sizes, and the output base, in that order. The strides include the length words. -/
def unionRankGridCode : Code Basis.standard 29 :=
  .seq rankGridInit (.loop (.lt gridCursor gridLimit) rankGridBody)

/-- Charge the maximum cost of a pair at the input caps, plus the grid traversal. -/
def unionRankGridTime (A B leftCap rightCap : ℕ) : ℕ :=
  (29 * (leftCap + rightCap) + 24) * (A * B) + 5

/-- Initialized read-only inputs for a union-rank grid. Only the output interval must be
disjoint from each input. -/
structure UnionRankGridInput {N A B : ℕ} (W leftCap rightCap cap aBase bBase pascalBase out : ℕ)
    (a : Fin A → Finset (Fin N)) (b : Fin B → Finset (Fin N)) (x : Data 29) : Prop where
  width_pos : 0 < W
  left_end : Fits W (aBase + A * (leftCap + 1))
  right_end : Fits W (bBase + B * (rightCap + 1))
  pascal_end : Fits W (pascalBase + (N + 1) * (cap + 1))
  out_end : Fits W (out + A * B)
  rank_fit : Fits W (TreeClient.maskLength N cap)
  length_sum_fit : Fits W (leftCap + rightCap)
  left_disjoint : DisjointWords out (A * B) aBase (A * (leftCap + 1))
  right_disjoint : DisjointWords out (A * B) bBase (B * (rightCap + 1))
  pascal_disjoint : DisjointWords out (A * B) pascalBase ((N + 1) * (cap + 1))
  left_mem : SparseDictionaryAt leftCap aBase a x.mem
  right_mem : SparseDictionaryAt rightCap bBase b x.mem
  pascal_mem : PascalAt N cap pascalBase x.mem
  ambient_reg : x.regs 4 = N
  pascal_reg : x.regs 5 = pascalBase
  pascal_stride : x.regs 6 = cap + 1
  left_base_reg : x.regs 18 = aBase
  right_base_reg : x.regs 19 = bBase
  left_stride_reg : x.regs 20 = leftCap + 1
  right_stride_reg : x.regs 21 = rightCap + 1
  left_size_reg : x.regs 22 = A
  right_size_reg : x.regs 23 = B
  out_reg : x.regs 24 = out

private theorem sparse_row_end_le {A cap : ℕ} (base : ℕ) (i : Fin A) :
    base + i.val * (cap + 1) + (cap + 1) ≤ base + A * (cap + 1) := by
  rw [Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)) base

private theorem sparse_row_off_lt {A cap : ℕ} (i : Fin A) {off : ℕ} (ho : off ≤ cap) :
    i.val * (cap + 1) + off < A * (cap + 1) := by
  calc
    _ < (i.val + 1) * (cap + 1) := by rw [Nat.succ_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)

private theorem sparse_row_holdsList {N A base cap : ℕ} {dict : Fin A → Finset (Fin N)}
    {mem : ℕ → ℕ} (h : SparseDictionaryAt cap base dict mem) (i : Fin A) :
    Block.HoldsList (base + i.val * (cap + 1) + 1) (sparsePositions (dict i)) mem := by
  intro j
  change mem (base + i.val * (cap + 1) + 1 + j.val) = (sparsePositions (dict i))[j.val]
  rw [Nat.add_assoc (base + i.val * (cap + 1)), Nat.add_comm 1,
    sparsePositions_get (dict i) j.val j.isLt]
  exact (h i).2.2 j.val (by simpa using j.isLt)

private theorem sparse_row_fits {W A base cap : ℕ}
    (h : Fits W (base + A * (cap + 1))) (i : Fin A) :
    Fits W i.val ∧ Fits W (i.val * (cap + 1)) ∧ Fits W (base + i.val * (cap + 1)) ∧
      Fits W (base + i.val * (cap + 1) + 1) := by
  have he := h.of_le (sparse_row_end_le (cap := cap) base i)
  have hOne := he.of_le (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le cap)) _)
  have hAddr := hOne.of_le (Nat.le_add_right _ _)
  have hOff := hAddr.of_le (Nat.le_add_left _ _)
  exact ⟨hOff.of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos cap)), hOff, hAddr, hOne⟩

/-- The exclusive ends of the four intervals accessed by a union-rank grid. -/
structure UnionRankGridBounds (L N A B leftCap rightCap cap aBase bBase pascalBase out : ℕ) : Prop where
  left_below : aBase + A * (leftCap + 1) ≤ L
  right_below : bBase + B * (rightCap + 1) ≤ L
  pascal_below : pascalBase + (N + 1) * (cap + 1) ≤ L
  out_below : out + A * B ≤ L

private theorem loadGridPair_execBounded {W L N A B leftCap rightCap cap aBase bBase pascalBase out : ℕ}
    {a : Fin A → Finset (Fin N)} {b : Fin B → Finset (Fin N)} {x : Data 29}
    (h : UnionRankGridInput W leftCap rightCap cap aBase bBase pascalBase out a b x)
    (hBelow : UnionRankGridBounds L N A B leftCap rightCap cap aBase bBase pascalBase out)
    (i : Fin (A * B)) (hi : x.regs gridCursor = i.val) (hone : x.regs gridOne = 1) :
    let uv := finProdFinEquiv.symm i
    ∃ y, ExecBounded W L loadGridPair x y 10 ∧
      y.regs 0 = aBase + uv.1.val * (leftCap + 1) + 1 ∧
      y.regs 1 = bBase + uv.2.val * (rightCap + 1) + 1 ∧
      y.regs 2 = (a uv.1).card ∧ y.regs 3 = (b uv.2).card ∧ y.mem = x.mem := by
  let uv := finProdFinEquiv.symm i
  have ha : i.val / B = uv.1.val := rfl
  have hb : i.val % B = uv.2.val := rfl
  obtain ⟨haOrd, haOff, haAddr, haPtr⟩ := sparse_row_fits h.left_end uv.1
  obtain ⟨hbOrd, hbOff, hbAddr, hbPtr⟩ := sparse_row_fits h.right_end uv.2
  have haRead := (h.left_mem uv.1).2.1
  have hbRead := (h.right_mem uv.2).2.1
  have haBelow : aBase + uv.1.val * (leftCap + 1) < L := by
    have hNext := (sparse_row_end_le (cap := leftCap) aBase uv.1).trans hBelow.left_below
    omega
  have hbBelow : bBase + uv.2.val * (rightCap + 1) < L := by
    have hNext := (sparse_row_end_le (cap := rightCap) bBase uv.2).trans hBelow.right_below
    omega
  dsimp only
  unfold loadGridPair
  refine ⟨?next, ?execute, ?post⟩
  case execute =>
    refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step2)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step3)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step4)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step5)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step6)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step7)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step8)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step9)
        (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_))))))))))).mono (by decide)
    all_goals try first
      | (wram_exec [h.right_size_reg, h.left_base_reg, h.right_base_reg, h.left_stride_reg, h.right_stride_reg,
          hi, hone, ha, hb, haOrd, haOff, haAddr, haPtr, hbOrd, hbOff, hbAddr, hbPtr, haBelow, hbBelow]; rfl)
      | exact True.intro
      | (simp only [Op.BoundedAccess]; assumption)
  case post =>
    wram_simp [haRead, hbRead, ha, hb]
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem storeGridRank_execBounded {W L out i value : ℕ} (x : Data 29)
    (hOut : x.regs gridOut = out) (hCursor : x.regs gridCursor = i)
    (hOne : x.regs gridOne = 1) (hRank : x.regs 7 = value)
    (hAddr : Fits W (out + i)) (hInc : Fits W (i + 1)) (hBelow : out + i < L) :
    ∃ y, ExecBounded W L storeGridRank x y 3 ∧ y.regs gridCursor = i + 1 ∧
      y.mem = (x.write (out + i) value).mem := by
  unfold storeGridRank
  refine ⟨?next, ?execute, ?post⟩
  case execute =>
    refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step2)
        (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_)))).mono (by decide)
    all_goals try first
      | (wram_exec [hOut, hCursor, hOne, hRank, hAddr, hInc, hBelow]; rfl)
      | exact True.intro
      | (simp only [Op.BoundedAccess]; assumption)
  case post => wram_simp [hRank, Data.write_mem]

private theorem sparse_row_data_le {N A base cap : ℕ} {dict : Fin A → Finset (Fin N)}
    {mem : ℕ → ℕ} (h : SparseDictionaryAt cap base dict mem)
    (i : Fin A) :
    base + i.val * (cap + 1) + 1 + (sparsePositions (dict i)).length ≤ base + A * (cap + 1) := by
  rw [sparsePositions_length, Nat.add_assoc (base + i.val * (cap + 1)), Nat.add_comm 1]
  exact (Nat.add_le_add_left (Nat.succ_le_succ (h i).1) _).trans (sparse_row_end_le base i)

private theorem sparsePositions_lt {N : ℕ} {S : Finset (Fin N)} {p : ℕ}
    (hp : p ∈ sparsePositions S) : p < N := by
  obtain ⟨k, _, rfl⟩ := mem_image.mp (mem_sparsePositions.mp hp)
  exact k.isLt

private theorem rankGridBody_execBounded {W L N A B leftCap rightCap cap aBase bBase pascalBase out : ℕ}
    {a : Fin A → Finset (Fin N)} {b : Fin B → Finset (Fin N)} {x : Data 29}
    (h : UnionRankGridInput W leftCap rightCap cap aBase bBase pascalBase out a b x)
    (hBelow : UnionRankGridBounds L N A B leftCap rightCap cap aBase bBase pascalBase out)
    (hCap : ∀ u v, (a u ∪ b v).card ≤ cap) (i : Fin (A * B))
    (hi : x.regs gridCursor = i.val) (hOne : x.regs gridOne = 1) :
    ∃ y, ExecBounded W L rankGridBody x y (29 * (leftCap + rightCap) + 22) ∧
      y.regs gridCursor = i.val + 1 ∧ y.mem = (x.write (out + i.val) (unionGridRank a b hCap i).val).mem := by
  let uv := finProdFinEquiv.symm i
  let xs := sparsePositions (a uv.1)
  let ys := sparsePositions (b uv.2)
  have hXS : xs.length ≤ leftCap := (sparsePositions_length _).trans_le (h.left_mem uv.1).1
  have hYS : ys.length ≤ rightCap := (sparsePositions_length _).trans_le (h.right_mem uv.2).1
  have hCount := h.length_sum_fit.of_le (Nat.add_le_add hXS hYS)
  have hUnionSize : (mergeUnion xs ys).length ≤ cap := by
    dsimp only [xs, ys]
    rw [mergeUnion_sparsePositions, sparsePositions_length]
    exact hCap uv.1 uv.2
  have hValue : (unionGridRank a b hCap i).val = rankPositions N 0 (mergeUnion xs ys) :=
    unionGridRank_val a b hCap i
  have hRankFit : Fits W (rankPositions N 0 (mergeUnion xs ys)) := hValue ▸
    h.rank_fit.of_le (unionGridRank a b hCap i).isLt.le
  obtain ⟨u, hu, hu0, hu1, hu2, hu3, huMem⟩ := loadGridPair_execBounded h hBelow i hi hOne
  obtain ⟨v, hv, ⟨hvRank, hvMem⟩, hvFrame⟩ :=
    TreeMain.execBounded_rename_post (show gridRankBank.Injective from Fin.castLE_injective _)
      (unionRankCode_execBounded xs ys (u.comap gridRankBank) h.width_pos
        (hu2.trans (sparsePositions_length _).symm) (hu3.trans (sparsePositions_length _).symm)
        ((hu.regs_eq (by decide)).trans h.ambient_reg)
        ((hu.regs_eq (by decide)).trans h.pascal_reg)
        ((hu.regs_eq (by decide)).trans h.pascal_stride)
        (by change Block.HoldsList (u.regs 0) xs u.mem
            rw [hu0, huMem]; exact sparse_row_holdsList h.left_mem uv.1)
        (by change Block.HoldsList (u.regs 1) ys u.mem
            rw [hu1, huMem]; exact sparse_row_holdsList h.right_mem uv.2)
        (fun _ hp => sparsePositions_lt hp) (fun _ hp => sparsePositions_lt hp)
        (show PascalAt N cap pascalBase u.mem from huMem.symm ▸ h.pascal_mem)
        (by change Fits W (u.regs 0 + xs.length); rw [hu0]
            exact h.left_end.of_le (sparse_row_data_le h.left_mem uv.1))
        (by change Fits W (u.regs 1 + ys.length); rw [hu1]
            exact h.right_end.of_le (sparse_row_data_le h.right_mem uv.2))
        hCount h.pascal_end hUnionSize hRankFit
        (by change u.regs 0 + xs.length ≤ L; rw [hu0]
            exact (sparse_row_data_le h.left_mem uv.1).trans hBelow.left_below)
        (by change u.regs 1 + ys.length ≤ L; rw [hu1]
            exact (sparse_row_data_le h.right_mem uv.2).trans hBelow.right_below)
        hBelow.pascal_below)
  change v.regs 7 = rankPositions N 0 (mergeUnion xs ys) at hvRank
  change v.mem = u.mem at hvMem
  have hvOut := (hvFrame gridOut (by decide)).trans ((hu.regs_eq (by decide)).trans h.out_reg)
  have hvCursor := (hvFrame gridCursor (by decide)).trans ((hu.regs_eq (by decide)).trans hi)
  have hvOne := (hvFrame gridOne (by decide)).trans ((hu.regs_eq (by decide)).trans hOne)
  have hAddr := h.out_end.of_le (Nat.add_le_add_left i.isLt.le out)
  have hInc := h.out_end.of_le ((Nat.succ_le_of_lt i.isLt).trans (Nat.le_add_left ..))
  obtain ⟨y, he, hyCursor, hyMem⟩ := storeGridRank_execBounded
    v hvOut hvCursor hvOne (hvRank.trans hValue.symm) hAddr hInc
      ((Nat.add_lt_add_left i.isLt out).trans_le hBelow.out_below)
  have hExec : ExecBounded W L rankGridBody x y (29 * (leftCap + rightCap) + 22) := by
    apply (hu.seq (hv.seq he)).mono
    have hBound := Nat.mul_le_mul_left 29 (Nat.add_le_add hXS hYS)
    unfold unionRankTime
    omega
  exact ⟨y, hExec, hyCursor, by rw [hyMem, Data.write_mem, Data.write_mem, hvMem, huMem]⟩

private theorem sparse_dictionary_frame {N A cap base out len : ℕ}
    {dict : Fin A → Finset (Fin N)} {x y : Data 29}
    (h : SparseDictionaryAt cap base dict x.mem)
    (hs : DisjointWords out len base (A * (cap + 1))) (hf : FrameWords x y out len) :
    SparseDictionaryAt cap base dict y.mem := by
  intro i
  obtain ⟨hCard, hv, hp⟩ := h i
  have hvOut := outside_words_of_disjoint hs (sparse_row_off_lt i (Nat.zero_le cap))
  rw [Nat.add_zero] at hvOut
  refine ⟨hCard, (hf _ hvOut).trans hv, fun j hj => ?_⟩
  have hk : j + 1 ≤ cap := (Nat.succ_le_of_lt hj).trans hCard
  rw [Nat.add_assoc, hf _ (outside_words_of_disjoint hs (sparse_row_off_lt i hk)), ← Nat.add_assoc]
  exact hp j hj

private abbrev gridInputReg (i : Fin 29) : Prop :=
  (4 ≤ i.val ∧ i.val ≤ 6) ∨ (18 ≤ i.val ∧ i.val ≤ 24)

private theorem grid_input_frame {W N A B leftCap rightCap cap aBase bBase pascalBase out : ℕ}
    {a : Fin A → Finset (Fin N)} {b : Fin B → Finset (Fin N)} {x y : Data 29}
    (h : UnionRankGridInput W leftCap rightCap cap aBase bBase pascalBase out a b x)
    (hf : FrameWords x y out (A * B))
    (hr : ∀ i, gridInputReg i → y.regs i = x.regs i) :
    UnionRankGridInput W leftCap rightCap cap aBase bBase pascalBase out a b y := by
  refine { h with
    left_mem := sparse_dictionary_frame h.left_mem h.left_disjoint hf
    right_mem := sparse_dictionary_frame h.right_mem h.right_disjoint hf
    pascal_mem := ?_
    ambient_reg := (hr _ (by decide)).trans h.ambient_reg
    pascal_reg := (hr _ (by decide)).trans h.pascal_reg
    pascal_stride := (hr _ (by decide)).trans h.pascal_stride
    left_base_reg := (hr _ (by decide)).trans h.left_base_reg
    right_base_reg := (hr _ (by decide)).trans h.right_base_reg
    left_stride_reg := (hr _ (by decide)).trans h.left_stride_reg
    right_stride_reg := (hr _ (by decide)).trans h.right_stride_reg
    left_size_reg := (hr _ (by decide)).trans h.left_size_reg
    right_size_reg := (hr _ (by decide)).trans h.right_size_reg
    out_reg := (hr _ (by decide)).trans h.out_reg }
  intro p hp k hk
  have hLt : p * (cap + 1) + k < (N + 1) * (cap + 1) := by
    have hm := Nat.mul_le_mul_right (cap + 1) hp
    rw [Nat.succ_mul]
    omega
  rw [Nat.add_assoc, hf _ (outside_words_of_disjoint h.pascal_disjoint hLt), ← Nat.add_assoc]
  exact h.pascal_mem p hp k hk

private theorem rankGridInit_execWithin {W A B : ℕ} (x : Data 29)
    (hW : 0 < W) (hA : x.regs gridLeftSize = A) (hB : x.regs gridRightSize = B)
    (hN : Fits W (A * B)) :
    ∃ y, ExecWithin W rankGridInit x y 3 ∧ y.regs gridLimit = A * B ∧
      y.regs gridCursor = 0 ∧ y.regs gridOne = 1 ∧ y.mem = x.mem := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow hW.ne'
  apply WP.exists_execWithin
  unfold rankGridInit
  wram_exec [hA, hB, hN, hOne]
  wram_simp

private theorem rankGridInit_preserves (i : Fin 29) (hi : gridInputReg i) :
    rankGridInit.Preserves i :=
  (show ∀ j : Fin 29, gridInputReg j → rankGridInit.Preserves j from by decide) i hi

private theorem rankGridBody_preserves (i : Fin 29) (hi : gridInputReg i) :
    rankGridBody.Preserves i :=
  (show ∀ j : Fin 29, gridInputReg j → rankGridBody.Preserves j from by decide) i hi

/-- Emit the exact-size row-major grid of canonical union ranks, preserving every word
outside its output. This grid can be used directly by the selector convolution. -/
theorem unionRankGridCode_execBounded {W L N A B leftCap rightCap cap aBase bBase pascalBase out : ℕ}
    {a : Fin A → Finset (Fin N)} {b : Fin B → Finset (Fin N)} {x : Data 29}
    (h : UnionRankGridInput W leftCap rightCap cap aBase bBase pascalBase out a b x)
    (hCap : ∀ u v, (a u ∪ b v).card ≤ cap)
    (hBelow : UnionRankGridBounds L N A B leftCap rightCap cap aBase bBase pascalBase out) :
    ∃ y, ExecBounded W L unionRankGridCode x y (unionRankGridTime A B leftCap rightCap) ∧
      (∀ i : Fin (A * B), y.mem (out + i.val) = (unionGridRank a b hCap i).val) ∧
      FrameWords x y out (A * B) := by
  obtain ⟨u, hu, huLimit, huCursor, huOne, huMem⟩ :=
    rankGridInit_execWithin x h.width_pos h.left_size_reg h.right_size_reg (h.out_end.of_le (Nat.le_add_left ..))
  let P (i : ℕ) (s : Data 29) :=
    UnionRankGridInput W leftCap rightCap cap aBase bBase pascalBase out a b s ∧
      s.regs gridLimit = A * B ∧ s.regs gridOne = 1 ∧
      (∀ j : Fin (A * B), j.val < i → s.mem (out + j.val) = (unionGridRank a b hCap j).val) ∧
      FrameWords x s out (A * B)
  have huFrame : FrameWords x u out (A * B) := fun j _ => congrFun huMem j
  have hInit : P (u.regs gridCursor) u := by
    refine ⟨grid_input_frame h huFrame (fun i hi => hu.regs_eq (rankGridInit_preserves i hi)),
      huLimit, huOne, ?_, huFrame⟩
    rw [huCursor]
    exact fun _ hlt => (Nat.not_lt_zero _ hlt).elim
  obtain ⟨y, he, hy, _⟩ := TreeMain.execBounded_loop_count (index := gridCursor) (limit := gridLimit)
    (body := rankGridBody) (N := A * B) P (fun _ hp => hp.2.1) (by
      intro s hs hi
      let i : Fin (A * B) := ⟨s.regs gridCursor, hi⟩
      obtain ⟨t, ht, htCursor, htMem⟩ := rankGridBody_execBounded hs.1 hBelow hCap i rfl hs.2.2.1
      have htFrame : FrameWords s t out (A * B) := by
        intro j hj
        rw [htMem]
        exact frame_words_of_write hi j hj
      refine ⟨t, ht, ⟨grid_input_frame hs.1 htFrame (fun r hr => ht.regs_eq (rankGridBody_preserves r hr)),
        (ht.regs_eq (by decide)).trans hs.2.1, (ht.regs_eq (by decide)).trans hs.2.2.1,
        ?_, frame_words_trans hs.2.2.2.2 htFrame⟩, htCursor⟩
      intro j hj
      rw [htMem]
      by_cases hEq : j = i
      · subst j
        exact Data.write_mem_self _ _ _
      · have hNe : out + j.val ≠ out + i.val := fun he => hEq (Fin.ext (Nat.add_left_cancel he))
        rw [Data.write_mem_of_ne hNe]
        exact hs.2.2.2.1 j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) (Fin.val_ne_of_ne hEq))) (by
          rw [huCursor]
          exact Nat.zero_le _) hInit
  have hExec : ExecBounded W L unionRankGridCode x y (unionRankGridTime A B leftCap rightCap) := by
    apply ((ExecBounded.of_execWithin_regOnly (by decide) hu).seq he).mono
    rw [huCursor, Nat.sub_zero, unionRankGridTime,
      Nat.mul_comm (A * B) (29 * (leftCap + rightCap) + 22 + 2),
      show 29 * (leftCap + rightCap) + 22 + 2 = 29 * (leftCap + rightCap) + 24 by rfl]
    omega
  exact ⟨y, hExec, fun i => hy.2.2.2.1 i i.isLt, hy.2.2.2.2⟩

/-- Emit the union ranks using ordinary word-RAM execution. -/
theorem unionRankGridCode_execWithin {W N A B leftCap rightCap cap aBase bBase pascalBase out : ℕ}
    {a : Fin A → Finset (Fin N)} {b : Fin B → Finset (Fin N)} {x : Data 29}
    (h : UnionRankGridInput W leftCap rightCap cap aBase bBase pascalBase out a b x)
    (hCap : ∀ u v, (a u ∪ b v).card ≤ cap) :
    ∃ y, ExecWithin W unionRankGridCode x y (unionRankGridTime A B leftCap rightCap) ∧
      (∀ i : Fin (A * B), y.mem (out + i.val) = (unionGridRank a b hCap i).val) ∧
      FrameWords x y out (A * B) := by
  obtain ⟨y, hRun, hPost⟩ := unionRankGridCode_execBounded h hCap
    ⟨h.left_end.le, h.right_end.le, h.pascal_end.le, h.out_end.le⟩
  exact ⟨y, hRun.toExecWithin, hPost⟩

end DesignPIR.Lib.SummariesAlt
