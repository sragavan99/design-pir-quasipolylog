import DesignPIR.Lib.SummariesAlt.UnionRankGrid

/-! Fill the rectangular Pascal table consumed by the sparse union-rank routine. -/

namespace DesignPIR.Lib.SummariesAlt

open Cslib.WordRAM DesignPIR.Lib.Tables Finset

private abbrev cursor : Fin 12 := 0
private abbrev limit : Fin 12 := 1
private abbrev one : Fin 12 := 2
private abbrev zero : Fin 12 := 3
private abbrev ambient : Fin 12 := 4
private abbrev baseAddr : Fin 12 := 5
private abbrev stride : Fin 12 := 6
private abbrev column : Fin 12 := 7
private abbrev prevAddr : Fin 12 := 8
private abbrev value : Fin 12 := 9
private abbrev other : Fin 12 := 10
private abbrev outAddr : Fin 12 := 11

private def pascalInit : Code Basis.standard 12 :=
  ram[
    one ← #1; zero ← #0; limit ← ambient + one; limit ← limit * stride; cursor ← #0
  ]

private def pascalSum : Code Basis.standard 12 :=
  ram[
    prevAddr ← cursor - stride; prevAddr ← baseAddr + prevAddr;
    value ← *prevAddr; prevAddr ← prevAddr - one; other ← *prevAddr;
    value ← value + other
  ]

private def pascalValue : Code Basis.standard 12 :=
  .seq (.op (.bin .mod column cursor stride)) <|
    .branch (.eq column zero) (.op (.copy value one)) <|
      .branch (.lt cursor stride) (.op (.copy value zero)) pascalSum

private def pascalWrite : Code Basis.standard 12 :=
  ram[outAddr ← baseAddr + cursor; *outAddr ← value; cursor ← cursor + one]

private def pascalStep : Code Basis.standard 12 := .seq pascalValue pascalWrite

/-- Fill the row-major Pascal table through row `N` and column `cap`.
Registers 4–6 hold and preserve `N`, the table base and `cap + 1`. -/
def pascalTableCode : Code Basis.standard 12 :=
  .seq pascalInit (.loop (.lt cursor limit) pascalStep)

/-- The number of words occupied by the Pascal table. -/
def pascalTableSpace (N cap : ℕ) : ℕ := (N + 1) * (cap + 1)

/-- An instruction allowance linear in the number of table entries. -/
def pascalTableTime (N cap : ℕ) : ℕ := 16 * pascalTableSpace N cap + 7

private def PascalPrefix (cap base length : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i < length, mem (base + i) = (i / (cap + 1)).choose (i % (cap + 1))

private theorem decode_cell {d p k : ℕ} (hk : k < d) :
    (p * d + k) / d = p ∧ (p * d + k) % d = k := by
  rw [Nat.mul_comm p d, Nat.add_comm (d * p) k, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hk),
    Nat.div_eq_of_lt hk, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  exact ⟨rfl, rfl⟩

/-- Every coefficient in the rectangle fits when the corresponding capped dictionary length fits. -/
theorem pascal_coefficient_fits {W N cap p k : ℕ} (hFit : Fits W (TreeClient.maskLength N cap))
    (hp : p ≤ N) (hk : k ≤ cap) : Fits W (p.choose k) := by
  by_cases hN : k ≤ N
  · apply hFit.of_le ((Nat.choose_le_choose k hp).trans ?_)
    unfold TreeClient.maskLength
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le (le_min hN hk)))
  · rw [Nat.choose_eq_zero_of_lt (hp.trans_lt (Nat.lt_of_not_ge hN))]
    exact fits_zero W

private theorem pascalInit_execWithin {W N cap base : ℕ} (x : Data 12)
    (hN : x.regs ambient = N) (hStride : x.regs stride = cap + 1)
    (hFit : Fits W (base + pascalTableSpace N cap)) :
    ∃ y, ExecWithin W pascalInit x y 5 ∧ y.regs cursor = 0 ∧
      y.regs limit = pascalTableSpace N cap ∧ y.regs one = 1 ∧ y.regs zero = 0 ∧ y.mem = x.mem := by
  have hTotal : Fits W ((N + 1) * (cap + 1)) := hFit.of_le (Nat.le_add_left ..)
  have hRows : Fits W (N + 1) := hTotal.of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos cap))
  have hOne := hRows.of_le (Nat.succ_le_succ (Nat.zero_le N))
  apply WP.exists_execWithin
  unfold pascalInit
  wram_exec [hN, hStride, hTotal, hRows, hOne]
  wram_simp [pascalTableSpace]

private theorem pascalColumn_execBounded {W L i cap : ℕ} (x : Data 12)
    (hi : x.regs cursor = i) (hs : x.regs stride = cap + 1) (hFit : Fits W (i % (cap + 1))) :
    ExecBounded W L (.op (.bin .mod column cursor stride) : Code Basis.standard 12) x
      (x.set column (i % (cap + 1))) 1 := by
  have hEval : Fits W (BinOp.mod.eval (x.regs cursor) (x.regs stride)) := by
    simpa only [BinOp.eval, hi, hs] using hFit
  simpa only [BinOp.eval, hi, hs] using
    (ExecBounded.bin (L := L) (x := x) (d := column) (f := .mod) (i := cursor) (j := stride) hEval)

private theorem pascalValue_execBounded {W L N cap base i : ℕ} (x : Data 12)
    (hI : x.regs cursor = i) (hBase : x.regs baseAddr = base) (hStride : x.regs stride = cap + 1)
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hi : i < pascalTableSpace N cap) (hEnd : Fits W (base + pascalTableSpace N cap))
    (hCoeffs : Fits W (TreeClient.maskLength N cap)) (hPrefix : PascalPrefix cap base i x.mem)
    (hBelow : base + pascalTableSpace N cap ≤ L) :
    ∃ y, ExecBounded W L pascalValue x y 11 ∧
      y.regs value = (i / (cap + 1)).choose (i % (cap + 1)) ∧ y.mem = x.mem := by
  let d := cap + 1
  let p := i / d
  let k := i % d
  have hd : 0 < d := Nat.succ_pos cap
  have hk : k < d := Nat.mod_lt _ hd
  have hp : p < N + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hi
  have hIFit := hEnd.of_le (hi.le.trans (Nat.le_add_left ..))
  have hModFit : Fits W (i % d) := hIFit.of_le (Nat.mod_le ..)
  have hChooseFit : Fits W (p.choose k) := pascal_coefficient_fits hCoeffs
    (Nat.le_of_lt_succ hp) (Nat.le_of_lt_succ hk)
  unfold pascalValue
  by_cases hK : k = 0
  · have hK' : i % (cap + 1) = 0 := hK
    let y := x.set column (i % (cap + 1))
    have hMod : ExecBounded W L (.op (.bin .mod column cursor stride) : Code Basis.standard 12) x y 1 :=
      pascalColumn_execBounded x hI hStride hModFit
    have hColZero : (Cond.eq column zero).Holds y := by
      rw [Cond.holds_eq]
      wram_simp [y, hK', hZero]
    let z := y.set value (y.regs one)
    refine ⟨z, (hMod.seq (ExecBounded.branch_pos hColZero ExecBounded.copy)).mono (by decide), ?_, rfl⟩
    wram_simp [z, y, hK', hOne, Nat.choose_zero_right]
  · have hK' : i % (cap + 1) ≠ 0 := hK
    by_cases hFirst : i < d
    · have hFirst' : i < cap + 1 := hFirst
      have hRowZero : i / (cap + 1) = 0 := Nat.div_eq_of_lt hFirst
      have hEntry : (0 : ℕ).choose (i % (cap + 1)) = 0 :=
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hK')
      let y := x.set column (i % (cap + 1))
      have hMod : ExecBounded W L (.op (.bin .mod column cursor stride) : Code Basis.standard 12) x y 1 :=
        pascalColumn_execBounded x hI hStride hModFit
      have hNonzero : ¬ (Cond.eq column zero).Holds y := by
        rw [Cond.holds_eq]
        wram_simp [y, hK', hZero]
      have hFirstRow : (Cond.lt cursor stride).Holds y := by
        rw [Cond.holds_lt]
        wram_simp [y, hI, hStride, hFirst']
      let z := y.set value (y.regs zero)
      refine ⟨z, (hMod.seq (ExecBounded.branch_neg hNonzero
        (ExecBounded.branch_pos hFirstRow ExecBounded.copy))).mono (by decide), ?_, rfl⟩
      wram_simp [z, y, hZero, hRowZero, hEntry]
    · have hFirst' : ¬ i < cap + 1 := hFirst
      have hpPos : 0 < p := Nat.div_pos (Nat.le_of_not_gt hFirst) hd
      have hkPos : 0 < k := Nat.pos_of_ne_zero hK
      have hPadd : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.succ_le_of_lt hpPos)
      have hKadd : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt hkPos)
      have hIDecode : p * d + k = i := by
        rw [Nat.mul_comm p d, Nat.add_comm]
        exact Nat.mod_add_div _ _
      have hMul : p * d = (p - 1) * d + d := by
        conv_lhs => rw [← hPadd, Nat.succ_mul]
      have hPrev : i - d = (p - 1) * d + k := by
        rw [hMul] at hIDecode
        omega
      have hLeft : i - d - 1 = (p - 1) * d + (k - 1) := by rw [hPrev]; omega
      have hSub : base + (i - d) - 1 = base + (i - d - 1) := by rw [hPrev]; omega
      have hPrevLt : i - d < i := Nat.sub_lt (by omega) hd
      have hLeftLt : i - d - 1 < i := (Nat.sub_le ..).trans_lt hPrevLt
      have hPrevWord := hPrefix (i - d) hPrevLt
      have hLeftWord := hPrefix (i - d - 1) hLeftLt
      have hPrevDecode := decode_cell (p := p - 1) hk
      have hLeftDecode := decode_cell (p := p - 1) ((Nat.sub_le _ 1).trans_lt hk)
      change x.mem (base + (i - d)) = ((i - d) / d).choose ((i - d) % d) at hPrevWord
      change x.mem (base + (i - d - 1)) = ((i - d - 1) / d).choose ((i - d - 1) % d) at hLeftWord
      conv at hPrevWord => rhs; rw [hPrev, hPrevDecode.1, hPrevDecode.2]
      conv at hLeftWord => rhs; rw [hLeft, hLeftDecode.1, hLeftDecode.2]
      have hRec : (p - 1).choose k + (p - 1).choose (k - 1) = p.choose k := by
        have e := (Nat.choose_succ_succ (p - 1) (k - 1)).symm
        change (p - 1).choose (k - 1) + (p - 1).choose (k - 1 + 1) =
          (p - 1 + 1).choose (k - 1 + 1) at e
        rw [hPadd, hKadd, Nat.add_comm] at e
        exact e
      have hSumFit : Fits W ((p - 1).choose k + (p - 1).choose (k - 1)) := hRec.symm ▸ hChooseFit
      have hPrevFit : Fits W (i - d) := hIFit.of_le (Nat.sub_le ..)
      have hPrevAddr : Fits W (base + (i - d)) :=
        hEnd.of_le (Nat.add_le_add_left (hPrevLt.trans hi).le _)
      have hLeftAddr : Fits W (base + (i - d) - 1) := hPrevAddr.of_le (Nat.sub_le ..)
      have hRead1 : x.mem (base + (i - (cap + 1))) = (p - 1).choose k := hPrevWord
      have hRead2 : x.mem (base + (i - (cap + 1)) - 1) = (p - 1).choose (k - 1) :=
        (congrArg x.mem hSub).trans hLeftWord
      have hOutFit : Fits W (x.mem (base + (i - (cap + 1))) +
          x.mem (base + (i - (cap + 1)) - 1)) := by rw [hRead1, hRead2]; exact hSumFit
      have hPrevBelow : base + (i - (cap + 1)) < L :=
        (Nat.add_lt_add_left (hPrevLt.trans hi) base).trans_le hBelow
      have hLeftBelow : base + (i - (cap + 1)) - 1 < L := (Nat.sub_le ..).trans_lt hPrevBelow
      unfold pascalSum
      refine ⟨?next, ?execute, ?post⟩
      case execute =>
        refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
            (op_execBoundedExact ?_ ?_) (.branch_neg ?_ (.branch_neg ?_ (ExecBoundedExact.seq (y := ?step2)
            (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step3)
            (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step4)
            (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step5)
            (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step6)
            (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_)))))))))).mono (by decide)
        all_goals try first
          | (wram_exec [hI, hStride, hModFit, hZero, hK', hFirst', hBase, hOne, hPrevFit, hPrevAddr, hLeftAddr,
              hOutFit, hPrevBelow, hLeftBelow]; rfl)
          | exact True.intro
          | (simp only [Op.BoundedAccess, Cond.holds_eq, Cond.holds_lt]
             first | assumption | wram_simp [hI, hStride, hModFit, hZero, hK', hFirst',
               hBase, hOne, hPrevFit, hPrevAddr, hLeftAddr, hOutFit, hPrevBelow, hLeftBelow])
      case post =>
        wram_simp [hRead1, hRead2]
        exact hRec

private theorem pascalWrite_execBounded {W L base i v : ℕ} (x : Data 12)
    (hI : x.regs cursor = i) (hBase : x.regs baseAddr = base)
    (hOne : x.regs one = 1) (hVal : x.regs value = v)
    (hAddr : Fits W (base + i)) (hSucc : Fits W (i + 1)) (hBelow : base + i < L) :
    ∃ y, ExecBounded W L pascalWrite x y 3 ∧ y.regs cursor = i + 1 ∧
      y.mem = (x.write (base + i) v).mem := by
  unfold pascalWrite
  refine ⟨?next, ?execute, ?post⟩
  case execute =>
    refine (ExecBoundedExact.within (ExecBoundedExact.seq (y := ?step1)
        (op_execBoundedExact ?_ ?_) (ExecBoundedExact.seq (y := ?step2)
        (op_execBoundedExact ?_ ?_) (op_execBoundedExact ?_ ?_)))).mono (by decide)
    all_goals try first
      | (wram_exec [hI, hBase, hOne, hVal, hAddr, hSucc, hBelow]; rfl)
      | exact True.intro
      | (simp only [Op.BoundedAccess]; assumption)
  case post => wram_simp [hVal, Data.write_mem]

/-- Generate the exact Pascal input for `unionRankGridCode`. Only table cells are written.
The end address and the capped dictionary length bound all address and coefficient arithmetic. -/
theorem pascalTableCode_execBounded {W L N cap base : ℕ} (x : Data 12)
    (hN : x.regs 4 = N) (hBase : x.regs 5 = base) (hStride : x.regs 6 = cap + 1)
    (hEnd : Fits W (base + pascalTableSpace N cap))
    (hCoeffs : Fits W (TreeClient.maskLength N cap)) (hBelow : base + pascalTableSpace N cap ≤ L) :
    ∃ y, ExecBounded W L pascalTableCode x y (pascalTableTime N cap) ∧ PascalAt N cap base y.mem ∧
      FrameWords x y base (pascalTableSpace N cap) ∧
      y.regs 4 = N ∧ y.regs 5 = base ∧ y.regs 6 = cap + 1 := by
  let cells := pascalTableSpace N cap
  obtain ⟨u, hu, huCursor, huLimit, huOne, huZero, huMem⟩ :=
    pascalInit_execWithin x hN hStride hEnd
  let P (i : ℕ) (s : Data 12) :=
    s.regs limit = cells ∧ s.regs baseAddr = base ∧ s.regs stride = cap + 1 ∧
      s.regs one = 1 ∧ s.regs zero = 0 ∧ PascalPrefix cap base i s.mem ∧ FrameWords x s base cells
  have hStart : P (u.regs cursor) u := by
    refine ⟨huLimit, (hu.regs_eq (by decide)).trans hBase, (hu.regs_eq (by decide)).trans hStride,
      huOne, huZero, ?_, fun j _ => congrFun huMem j⟩
    rw [huCursor]
    exact fun i hi => (Nat.not_lt_zero i hi).elim
  obtain ⟨y, he, hy, _⟩ := TreeMain.execBounded_loop_count (index := cursor) (limit := limit)
    (body := pascalStep) (N := cells) P (fun _ h => h.1) (by
      intro s hs hi
      obtain ⟨hLim, hB, hS, hOne, hZero, hPrefix, hFrame⟩ := hs
      let i := s.regs cursor
      obtain ⟨v, hv, hvVal, hvMem⟩ := pascalValue_execBounded s rfl hB hS hOne hZero hi hEnd hCoeffs hPrefix hBelow
      have hAddr := hEnd.of_le (Nat.add_le_add_left hi.le base)
      have hSucc := hEnd.of_le ((Nat.succ_le_of_lt hi).trans (Nat.le_add_left ..))
      obtain ⟨t, ht, htCursor, htMem⟩ := pascalWrite_execBounded v (hv.regs_eq (by decide))
        ((hv.regs_eq (by decide)).trans hB) ((hv.regs_eq (by decide)).trans hOne) hvVal hAddr hSucc
        ((Nat.add_lt_add_left hi base).trans_le hBelow)
      have he : ExecBounded W L pascalStep s t 14 := hv.seq ht
      rw [Data.write_mem, hvMem, ← Data.write_mem] at htMem
      refine ⟨t, he, ⟨(he.regs_eq (by decide)).trans hLim, (he.regs_eq (by decide)).trans hB,
        (he.regs_eq (by decide)).trans hS, (he.regs_eq (by decide)).trans hOne,
        (he.regs_eq (by decide)).trans hZero, ?_, ?_⟩, htCursor⟩
      · intro j hj
        rw [htMem]
        by_cases hEq : j = i
        · subst j
          exact Data.write_mem_self _ _ _
        · rw [Data.write_mem_of_ne (fun e => hEq (Nat.add_left_cancel e))]
          exact hPrefix j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hEq)
      · apply frame_words_trans hFrame
        intro addr hOutside
        rw [htMem]
        exact frame_words_of_write hi addr hOutside)
    (by rw [huCursor]; exact Nat.zero_le _) hStart
  have hExec : ExecBounded W L pascalTableCode x y (pascalTableTime N cap) := by
    apply ((ExecBounded.of_execWithin_regOnly (by decide) hu).seq he).mono
    rw [huCursor, Nat.sub_zero]
    change 5 + (cells * (14 + 2) + 2) ≤ 16 * cells + 7
    rw [Nat.mul_comm cells]
    omega
  refine ⟨y, hExec, ?_, hy.2.2.2.2.2.2, (hExec.regs_eq (by decide)).trans hN,
    (hExec.regs_eq (by decide)).trans hBase, (hExec.regs_eq (by decide)).trans hStride⟩
  intro p hp k hk
  let d := cap + 1
  have hk' : k < d := Nat.lt_succ_of_le hk
  have hi : p * d + k < cells := calc
    _ < (p + 1) * d := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left hk' _
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ hp)
  have hCell := hy.2.2.2.2.2.1 _ hi
  have hDecode := decode_cell (p := p) hk'
  rw [hDecode.1, hDecode.2, ← Nat.add_assoc] at hCell
  exact hCell

/-- Execute Pascal table generation under the ordinary word-RAM semantics. -/
theorem pascalTableCode_execWithin {W N cap base : ℕ} (x : Data 12)
    (hN : x.regs 4 = N) (hBase : x.regs 5 = base) (hStride : x.regs 6 = cap + 1)
    (hEnd : Fits W (base + pascalTableSpace N cap))
    (hCoeffs : Fits W (TreeClient.maskLength N cap)) :
    ∃ y, ExecWithin W pascalTableCode x y (pascalTableTime N cap) ∧ PascalAt N cap base y.mem ∧
      FrameWords x y base (pascalTableSpace N cap) ∧
      y.regs 4 = N ∧ y.regs 5 = base ∧ y.regs 6 = cap + 1 := by
  obtain ⟨y, hy, hPost⟩ := pascalTableCode_execBounded x hN hBase hStride hEnd hCoeffs le_rfl
  exact ⟨y, hy.toExecWithin, hPost⟩

end DesignPIR.Lib.SummariesAlt
