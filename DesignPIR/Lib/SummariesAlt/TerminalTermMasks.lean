import DesignPIR.Lib.SummariesAlt.TraceDecodeAgreement
import DesignPIR.Lib.SummariesAlt.SelectorRowWriter
import DesignPIR.Statements.Tower
import DesignPIR.Lib.Legacy.Statements.Tower
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! Emit the matching fixed-stage tower terms as packed subset masks. -/

namespace DesignPIR.Lib.Summaries

open Cslib.WordRAM DesignPIR.Lib.SummariesAlt DesignPIR.Lib.Tables Finset

private def terminalMaskConstants : List ℕ → Code Basis.standard 7
  | [] => .op (.copy 4 4)
  | value :: rest =>
    .seq (.op (.const 6 value)) <|
    .seq (.op (.store 2 6)) <|
    .seq (.op (.bin .add 2 2 4)) (terminalMaskConstants rest)

private def terminalMaskMatches (answer : ℕ) (rows : List (ℕ × List ℕ)) : List (List ℕ) :=
  rows.filterMap fun row => if row.1 = answer then some row.2 else none

private def terminalMaskScan : List (ℕ × List ℕ) → Code Basis.standard 7
  | [] => .op (.copy 4 4)
  | row :: more =>
    .seq (.op (.const 5 row.1)) <|
    .seq (.branch (.eq 5 0)
      (.seq (terminalMaskConstants row.2) (.op (.bin .add 3 3 4)))
      (.op (.copy 4 4))) (terminalMaskScan more)

private def terminalMaskScanTime : List (ℕ × List ℕ) → ℕ
  | [] => 1
  | row :: more => 3 * row.2.length + 4 + terminalMaskScanTime more

private theorem terminalMaskConstants_exec {W L : ℕ} (words : List ℕ) (x : Data 7)
    (hone : x.regs 4 = 1) (hwords : ∀ v ∈ words, Fits W v)
    (hfit : Fits W (x.regs 2 + words.length)) (hL : x.regs 2 + words.length ≤ L) :
    ∃ y, ExecBounded W L (terminalMaskConstants words) x y (3 * words.length + 1) ∧
      y.regs 2 = x.regs 2 + words.length ∧ y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧
      y.regs 3 = x.regs 3 ∧ y.regs 4 = 1 ∧ Block.HoldsList (x.regs 2) words y.mem ∧
      FrameWords x y (x.regs 2) words.length := by
  induction words generalizing x with
  | nil =>
    let y := x.set 4 (x.regs 4)
    exact ⟨y, ExecBounded.copy, by simp [y], rfl, rfl, rfl, hone, Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | cons value rest ih =>
    let a := x.set 6 value
    let b := a.write (a.regs 2) (a.regs 6)
    let c := b.set 2 (x.regs 2 + 1)
    have ha : ExecBounded (B := Basis.standard) W L (.op (.const 6 value)) x a 1 :=
      ExecBounded.const (hwords value (List.mem_cons_self))
    have hb : ExecBounded (B := Basis.standard) W L (.op (.store 2 6)) a b 1 :=
      ExecBounded.store (by change x.regs 2 < L; simp only [List.length_cons] at hL; omega)
    have hbAdd : BinOp.eval .add (b.regs 2) (b.regs 4) = x.regs 2 + 1 := by
      change x.regs 2 + x.regs 4 = _
      rw [hone]
    have hc : ExecBounded W L (.op (.bin .add 2 2 4)) b c 1 := by
      have h := hfit.of_le (show x.regs 2 + 1 ≤ x.regs 2 + (value :: rest).length by simp)
      simpa only [c, hbAdd] using
        (ExecBounded.bin (L := L) (x := b) (f := .add) (d := 2) (i := 2) (j := 4) (hbAdd.symm ▸ h))
    have hcEnd : c.regs 2 + rest.length = x.regs 2 + (value :: rest).length := by
      change x.regs 2 + 1 + rest.length = _
      simp only [List.length_cons]
      omega
    obtain ⟨y, hy, hy2, hy0, hy1, hy3, hy4, hyRows, hyFrame⟩ := ih c hone
      (fun v hv => hwords v (List.mem_cons_of_mem _ hv)) (hcEnd.symm ▸ hfit) (hcEnd.symm ▸ hL)
    have hhead : Block.HoldsList (x.regs 2) [value] y.mem := by
      intro i
      have hzero : i.val = 0 := by have := i.isLt; simp_all
      have hh : y.mem (x.regs 2) = c.mem (x.regs 2) := by
        apply hyFrame
        exact Or.inl (show x.regs 2 < x.regs 2 + 1 by omega)
      have hi : i = 0 := Fin.ext hzero
      subst i
      change y.mem (x.regs 2 + 0) = value
      rw [Nat.add_zero, hh]
      simp [a, b, c]
    refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono (by simp only [List.length_cons]; omega),
      hy2.trans hcEnd, hy0, hy1, hy3, hy4, hhead.append hyRows, ?_⟩
    intro p hp
    have hcop : c.mem p = x.mem p := by
      have hn : p ≠ x.regs 2 := by unfold OutsideWords at hp; simp only [List.length_cons] at hp; omega
      simp [c, b, a, hn]
    refine (hyFrame p ?_).trans hcop
    unfold OutsideWords at hp ⊢
    change p < x.regs 2 + 1 ∨ x.regs 2 + 1 + rest.length ≤ p
    simp only [List.length_cons] at hp
    omega

private theorem terminalMaskScan_exec {W L : ℕ} (rows : List (ℕ × List ℕ)) (x : Data 7)
    (hone : x.regs 4 = 1)
    (hwords : ∀ row ∈ rows, Fits W row.1 ∧ ∀ v ∈ row.2, Fits W v)
    (hfit : Fits W (x.regs 2 + (terminalMaskMatches (x.regs 0) rows).flatten.length))
    (hL : x.regs 2 + (terminalMaskMatches (x.regs 0) rows).flatten.length ≤ L)
    (hcount : Fits W (x.regs 3 + (terminalMaskMatches (x.regs 0) rows).length)) :
    let selected := terminalMaskMatches (x.regs 0) rows
    ∃ y, ExecBounded W L (terminalMaskScan rows) x y (terminalMaskScanTime rows) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 4 = 1 ∧
      y.regs 2 = x.regs 2 + selected.flatten.length ∧ y.regs 3 = x.regs 3 + selected.length ∧
      Block.HoldsList (x.regs 2) selected.flatten y.mem ∧ FrameWords x y (x.regs 2) selected.flatten.length := by
  dsimp only
  induction rows generalizing x with
  | nil =>
    let y := x.set 4 (x.regs 4)
    exact ⟨y, ExecBounded.copy, rfl, rfl, hone, by simp [y, terminalMaskMatches],
      by simp [y, terminalMaskMatches], Block.holdsList_nil _ _, fun _ _ => rfl⟩
  | cons row more ih =>
    let a := x.set 5 row.1
    have ha : ExecBounded (B := Basis.standard) W L (.op (.const 5 row.1)) x a 1 :=
      ExecBounded.const (hwords _ List.mem_cons_self).1
    by_cases hm : row.1 = x.regs 0
    · have hmatch : terminalMaskMatches (x.regs 0) (row :: more) =
          row.2 :: terminalMaskMatches (x.regs 0) more := by simp [terminalMaskMatches, hm]
      rw [hmatch, List.flatten_cons, List.length_append] at hfit hL
      rw [hmatch, List.length_cons] at hcount
      have ha2 : a.regs 2 = x.regs 2 := rfl
      obtain ⟨b, hb, hb2, hb0, hb1, hb3, hb4, hbWords, hbMem⟩ := terminalMaskConstants_exec (L := L) row.2 a hone
        (hwords _ List.mem_cons_self).2 (hfit.of_le (by rw [ha2]; omega))
        (by rw [ha2]; omega)
      let c := b.set 3 (x.regs 3 + 1)
      have hcAdd : BinOp.eval .add (b.regs 3) (b.regs 4) = x.regs 3 + 1 := by
        rw [← show a.regs 3 = x.regs 3 from rfl, ← hb3, ← hb4]
        rfl
      have hc : ExecBounded W L (.op (.bin .add 3 3 4)) b c 1 := by
        have h := hcount.of_le (by omega : x.regs 3 + 1 ≤ x.regs 3 + ((terminalMaskMatches (x.regs 0) more).length + 1))
        simpa only [c, hcAdd] using
          (ExecBounded.bin (L := L) (x := b) (f := .add) (d := 3) (i := 3) (j := 4) (hcAdd.symm ▸ h))
      have hc0 : c.regs 0 = x.regs 0 := hb0
      have hc2 : c.regs 2 = x.regs 2 + row.2.length := hb2
      have hc3 : c.regs 3 = x.regs 3 + 1 := rfl
      have hc4 : c.regs 4 = 1 := hb4
      obtain ⟨y, hy, hy0, hy1, hy4, hy2, hy3, hyWords, hyMem⟩ :=
        ih c hc4 (fun r hr => hwords r (List.mem_cons_of_mem _ hr))
          (by rw [hc2, hc0, Nat.add_assoc]; exact hfit)
          (by rw [hc2, hc0, Nat.add_assoc]; exact hL)
          (by rw [hc3, hc0]; convert hcount using 1; omega)
      have hcond : (Cond.eq (5 : Fin 7) 0).Holds a := hm
      rw [hmatch, List.flatten_cons, List.length_cons]
      refine ⟨y, (ha.seq ((hb.seq hc).branch_pos hcond |>.seq hy)).mono (by simp [terminalMaskScanTime]; omega),
        hy0.trans hc0, hy1.trans hb1, hy4, ?_, ?_, ?_, ?_⟩
      · rw [hy2, hc2, hc0, List.length_append, Nat.add_assoc]
      · rw [hy3, hc3, hc0]
        omega
      · have hhead : Block.HoldsList (x.regs 2) row.2 y.mem :=
          hbWords.frame fun p _ hp => hyMem p (Or.inl (hc2.symm ▸ hp))
        rw [hc0, hc2] at hyWords
        exact hhead.append hyWords
      · intro p hp
        unfold OutsideWords at hp
        rw [List.length_append] at hp
        rw [hyMem p (by unfold OutsideWords; rw [hc0, hc2]; omega)]
        exact hbMem p (by unfold OutsideWords; omega)
    · have hmatch : terminalMaskMatches (x.regs 0) (row :: more) =
          terminalMaskMatches (x.regs 0) more := by simp [terminalMaskMatches, hm]
      rw [hmatch] at hfit hL hcount
      have hcond : ¬(Cond.eq (5 : Fin 7) 0).Holds a := hm
      let b := a.set 4 (a.regs 4)
      have hb : ExecBounded (B := Basis.standard) W L (.op (.copy 4 4)) a b 1 := ExecBounded.copy
      obtain ⟨y, hy, hy0, hy1, hy4, hy2, hy3, hyWords, hym⟩ :=
        ih b hone (fun r hr => hwords r (List.mem_cons_of_mem _ hr)) hfit hL hcount
      rw [hmatch]
      exact ⟨y, (ha.seq ((hb.branch_neg hcond).seq hy)).mono (by simp [terminalMaskScanTime]; omega),
        hy0, hy1, hy4, hy2, hy3, hyWords, hym⟩

private abbrev TerminalSet (j : ℕ) := Finset (Fin (lagrangeWidth j))

private abbrev TerminalTerm (j : ℕ) := TerminalSet j × Finset (TerminalSet j)

private noncomputable def terminalTermRows (j : ℕ) : List (ℕ × List ℕ) :=
  (lagrangeTower j).terms.toList.map fun m => (finsetPositionMask m.1, m.2.toList.map finsetPositionMask)

/-- The terms with the specified answer, in the order scanned by the fixed-stage program. -/
noncomputable def terminalMatchingTerms (j : ℕ) (answer : TerminalSet j) : List (TerminalTerm j) :=
  (lagrangeTower j).terms.toList.filter (fun m => decide (m.1 = answer))

/-- The number of matching terms returned by the scanner. -/
noncomputable abbrev terminalMatchingTermCount (j : ℕ) (answer : Finset (Fin (lagrangeWidth j))) : ℕ :=
  (terminalMatchingTerms j answer).length

private theorem terminal_matching_term_mem {j : ℕ} {answer : TerminalSet j} {term : TerminalTerm j} :
    term ∈ terminalMatchingTerms j answer ↔ term ∈
      (lagrangeTower j).terms.filter (fun m => m.1 = answer) := by
  simp [terminalMatchingTerms]

private noncomputable def orderedFinsetEquiv {α : Type} (s : Finset α) (xs : List α)
    (hNodup : xs.Nodup) (hMem : ∀ a, a ∈ xs ↔ a ∈ s) : Fin xs.length ≃ s :=
  Equiv.ofBijective (fun i => ⟨xs[i.val], (hMem _).mp (List.getElem_mem i.isLt)⟩) (by
    constructor
    · intro i k he
      exact Fin.ext (hNodup.getElem_inj.mp (congrArg Subtype.val he))
    · intro a
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp ((hMem a.val).mpr a.property)
      exact ⟨⟨k, hk⟩, Subtype.ext he⟩)

/-- Runtime term ordinals enumerate precisely the frozen matching terms. -/
noncomputable def terminalMatchingTermEquiv (j : ℕ) (answer : Finset (Fin (lagrangeWidth j))) :
    Fin (terminalMatchingTermCount j answer) ≃ SelectorMatchingTerm j answer :=
  orderedFinsetEquiv _ (terminalMatchingTerms j answer)
    ((Finset.nodup_toList _).filter _) (fun _ => terminal_matching_term_mem)

private theorem terminal_term_factor_count (tower : Legacy.Statements.lem_tower)
    {j : ℕ} {answer : TerminalSet j} (term : SelectorMatchingTerm j answer) :
    term.val.2.card = 2 ^ j :=
  ((tower j).2.2.2.1 _ (Finset.mem_filter.mp term.property).1).1

/-- The scanner orders one term's query sets by their fixed list order. The tower
certificate gives the same factor count for every term at this stage. -/
noncomputable def terminalTermFactorEquiv (tower : Legacy.Statements.lem_tower)
    {j : ℕ} {answer : Finset (Fin (lagrangeWidth j))} (term : SelectorMatchingTerm j answer) :
    Fin (2 ^ j) ≃ term.val.2 :=
  (finCongr ((Finset.length_toList _).trans (terminal_term_factor_count tower term)).symm).trans
    (orderedFinsetEquiv term.val.2 term.val.2.toList (Finset.nodup_toList _) (fun _ => Finset.mem_toList))

/-- Packed ambient query-set masks, in term-major order. -/
noncomputable def terminalTermMaskWords (j : ℕ) (answer : Finset (Fin (lagrangeWidth j))) : List ℕ :=
  ((terminalMatchingTerms j answer).map (fun m => m.2.toList.map finsetPositionMask)).flatten

private theorem terminalMaskMatches_eq {j : ℕ} (answer : TerminalSet j) :
    terminalMaskMatches (finsetPositionMask answer) (terminalTermRows j) =
      (terminalMatchingTerms j answer).map (fun m => m.2.toList.map finsetPositionMask) := by
  unfold terminalTermRows terminalMatchingTerms
  generalize (lagrangeTower j).terms.toList = terms
  induction terms with
  | nil => rfl
  | cons term terms ih =>
    have hcode : finsetPositionMask term.1 = finsetPositionMask answer ↔ term.1 = answer :=
      finsetPositionMask_injective.eq_iff
    by_cases h : term.1 = answer <;>
      simp [terminalMaskMatches, hcode, h, terminalMaskMatches] at ih ⊢ <;> rw [ih]

/-- Registers 0 and 1 contain the ambient terminal answer mask and base address.
The exclusive output cursor and count of matching terms are returned in slots 2 and 3. -/
noncomputable def terminalTermMasksCode (j : ℕ) : Code Basis.standard 7 :=
  .seq (.op (.copy 2 1)) <|
    .seq (.op (.const 3 0)) <|
    .seq (.op (.const 4 1)) (terminalMaskScan (terminalTermRows j))

/-- Fixed-stage worst-case instruction count. -/
noncomputable def terminalTermMasksTime (j : ℕ) : ℕ :=
  3 + terminalMaskScanTime (terminalTermRows j)

/-- Emit every matching term's factor masks. An answer with no matching terms
returns a zero count and an empty output block. -/
theorem terminal_term_masks_execBounded {W L j : ℕ} {x : Data 7}
    (answer : Finset (Fin (lagrangeWidth j))) (hAnswer : x.regs 0 = finsetPositionMask answer)
    (hOne : Fits W 1) (hWidth : lagrangeWidth j ≤ W)
    (hCount : Fits W (terminalMatchingTermCount j answer))
    (hFit : Fits W (x.regs 1 + (terminalTermMaskWords j answer).length))
    (hL : x.regs 1 + (terminalTermMaskWords j answer).length ≤ L) :
    ∃ y, ExecBounded W L (terminalTermMasksCode j) x y (terminalTermMasksTime j) ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧
      y.regs 2 = x.regs 1 + (terminalTermMaskWords j answer).length ∧
      y.regs 3 = terminalMatchingTermCount j answer ∧
      Block.HoldsList (x.regs 1) (terminalTermMaskWords j answer) y.mem ∧
      FrameWords x y (x.regs 1) (terminalTermMaskWords j answer).length := by
  let a := x.set 2 (x.regs 1)
  let b := a.set 3 0
  let c := b.set 4 1
  have ha : ExecBounded (B := Basis.standard) W L (.op (.copy 2 1)) x a 1 := ExecBounded.copy
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const 3 0)) a b 1 := ExecBounded.const (fits_zero W)
  have hc : ExecBounded (B := Basis.standard) W L (.op (.const 4 1)) b c 1 := ExecBounded.const hOne
  have hWords (row : ℕ × List ℕ) (hRow : row ∈ terminalTermRows j) :
      Fits W row.1 ∧ ∀ v ∈ row.2, Fits W v := by
    obtain ⟨term, _, rfl⟩ := List.mem_map.mp hRow
    have hMask (s : TerminalSet j) : Fits W (finsetPositionMask s) :=
      (finsetPositionMask_fits s).trans_le (Nat.pow_le_pow_right (by decide) hWidth)
    exact ⟨hMask _, fun _ hv => by obtain ⟨s, _, rfl⟩ := List.mem_map.mp hv; exact hMask s⟩
  have hSelected : terminalMaskMatches (c.regs 0) (terminalTermRows j) =
      (terminalMatchingTerms j answer).map (fun m => m.2.toList.map finsetPositionMask) := by
    change terminalMaskMatches (x.regs 0) (terminalTermRows j) = _
    rw [hAnswer, terminalMaskMatches_eq]
  have hcFit : Fits W (c.regs 2 + (terminalMaskMatches (c.regs 0) (terminalTermRows j)).flatten.length) := by
    rw [hSelected]
    exact hFit
  have hcL : c.regs 2 + (terminalMaskMatches (c.regs 0) (terminalTermRows j)).flatten.length ≤ L := by
    rw [hSelected]
    exact hL
  have hcCount : Fits W (c.regs 3 + (terminalMaskMatches (c.regs 0) (terminalTermRows j)).length) := by
    rw [hSelected, List.length_map, show c.regs 3 = 0 from rfl, Nat.zero_add]
    exact hCount
  obtain ⟨y, hy, hy0, hy1, _, hy2, hy3, hyRows, hyFrame⟩ :=
    terminalMaskScan_exec _ c rfl hWords hcFit hcL hcCount
  rw [hSelected] at hy2 hy3 hyRows hyFrame
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono (by unfold terminalTermMasksTime; omega),
    hy0, hy1, hy2, ?_, hyRows, hyFrame⟩
  simpa only [List.length_map, show c.regs 3 = 0 from rfl, Nat.zero_add] using hy3

private theorem terminalTermMaskWords_fixed {j : ℕ} (tower : Legacy.Statements.lem_tower)
    (answer : Finset (Fin (lagrangeWidth j))) :
    terminalTermMaskWords j answer =
      List.ofFn (fun k : Fin (terminalMatchingTermCount j answer * 2 ^ j) =>
        let (i, a) := finProdFinEquiv.symm k
        finsetPositionMask ((terminalTermFactorEquiv tower
          (terminalMatchingTermEquiv j answer i) a).val)) := by
  rw [List.ofFn_mul]
  unfold terminalTermMaskWords
  apply congrArg List.flatten
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.ofFn
  funext i
  rw [← List.ofFn_getElem_eq_map]
  have hCount := terminal_term_factor_count tower (terminalMatchingTermEquiv j answer i)
  change (terminalMatchingTerms j answer)[i.val].2.card = 2 ^ j at hCount
  refine List.ext_getElem (by simpa using hCount) ?_
  intro k hk hl
  simp only [List.getElem_ofFn]
  have hk' : k < 2 ^ j := by simpa using hl
  let p : Fin (terminalMatchingTermCount j answer * 2 ^ j) :=
    finProdFinEquiv (i, (⟨k, hk'⟩ : Fin (2 ^ j)))
  have hval : p.val = i.val * 2 ^ j + k := by
    change k + 2 ^ j * i.val = _
    ac_rfl
  have hPair (hIndex : i.val * 2 ^ j + k < terminalMatchingTermCount j answer * 2 ^ j) :
      (⟨i.val * 2 ^ j + k, hIndex⟩ : Fin (terminalMatchingTermCount j answer * 2 ^ j)) = p :=
    Fin.ext hval.symm
  rw [hPair]
  rw [show finProdFinEquiv.symm p = (i, ⟨k, hk'⟩) from Equiv.symm_apply_apply _ _]
  rfl

/-- Read the factor masks for the selected term at its fixed stride. This is
the source row required by `selector_linear_factors_execBounded`. -/
theorem terminal_term_masks_row_at {j base : ℕ} {mem : ℕ → ℕ}
    (tower : Legacy.Statements.lem_tower) (answer : Finset (Fin (lagrangeWidth j)))
    (hRows : Block.HoldsList base (terminalTermMaskWords j answer) mem)
    (i : Fin (terminalMatchingTermCount j answer)) :
    Block.HoldsList (base + i.val * 2 ^ j)
      (List.ofFn fun a : Fin (2 ^ j) =>
        finsetPositionMask ((terminalTermFactorEquiv tower (terminalMatchingTermEquiv j answer i) a).val))
      mem := by
  rw [terminalTermMaskWords_fixed tower answer] at hRows
  intro a
  let k : Fin (2 ^ j) := ⟨a.val, by simpa using a.isLt⟩
  let p := finProdFinEquiv (i, k)
  have ha := hRows.get p.val (by simpa only [List.length_ofFn] using p.isLt)
  simp only [List.getElem_ofFn] at ha
  change mem (base + p.val) = (let (t, f) := finProdFinEquiv.symm p
    finsetPositionMask ((terminalTermFactorEquiv tower (terminalMatchingTermEquiv j answer t) f).val)) at ha
  rw [show finProdFinEquiv.symm p = (i, k) from Equiv.symm_apply_apply _ _] at ha
  have hp : p.val = i.val * 2 ^ j + a.val := by
    change a.val + 2 ^ j * i.val = _
    ac_rfl
  change mem (base + i.val * 2 ^ j + a.val) =
    (List.ofFn fun f => finsetPositionMask
      ((terminalTermFactorEquiv tower (terminalMatchingTermEquiv j answer i) f).val))[a.val]
  rw [Nat.add_assoc, ← hp, List.getElem_ofFn]
  exact ha

/-- Every emitted term has exactly the fixed factor stride of its tower stage. -/
theorem terminal_term_mask_words_length {j : ℕ} (tower : Legacy.Statements.lem_tower)
    (answer : Finset (Fin (lagrangeWidth j))) :
    (terminalTermMaskWords j answer).length = terminalMatchingTermCount j answer * 2 ^ j := by
  rw [terminalTermMaskWords_fixed tower answer, List.length_ofFn]

end DesignPIR.Lib.Summaries
