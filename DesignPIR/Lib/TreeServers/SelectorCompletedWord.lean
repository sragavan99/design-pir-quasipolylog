import DesignPIR.Lib.SummariesAlt.SelectorRowWriter
import DesignPIR.Lib.Summaries.PathEvaluation
import DesignPIR.Lib.TreeServers.RecordInverse

/-! One consistent completed terminal word supplies all of the matching term's entry plans. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM RamKit Summaries SummariesAlt

open Classical in
/-- Use any shared-compatible extension of the whole terminal word for each of
its entry forms. The same encoded parent record can be reused across all term factors. -/
theorem masked_selector_entry_eq_path_plan_of_extension
    {DB Alphabet X I O : Type} [Fintype Alphabet] [Fintype X] [DecidableEq X]
    {D e j jStar : ℕ} {labels : TruncationLabels j jStar}
    (task : PolynomialSelectorTask DB Alphabet X I O D)
    (hD : D ≤ lagrangeWidth j) (diamond : Alphabet) (S : BlockSummaryFamily Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar) (κ : I) (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (z : Fin (lagrangeWidth j) → Alphabet)
    (hshared : (fun r : (labels.path p.1).sharedPositions => z r) = p.2)
    (hterminal : z ∘ (labels.path p.1).terminalEmbedding ν = σ)
    (u : Finset (Fin (lagrangeWidth jStar))) (hu : u ∈ lagrangeQueryDictionary jStar)
    {construction : TruncationConstruction labels} {data : TruncationData labels}
    {ψ : StageField j →ₗ[F2] F2} (hc : construction.Valid) (hd : construction.MatchesData data ψ)
    (hs : IsSummaryLayout data S layout) (x : SelectorTarget X e j → F2) :
    let Y := task.maskedTable hD diamond (lagrangeQueryDictionary j) κ x
    maskedSelectorEntryLinear task hD diamond S layout κ p ν σ u x =
      (pathEntryPlan construction p.1 ν u).eval
        (cast (congrArg StageEntries construction.stage_eq.symm)
          (EntryVector.ofBinary (tableRead Y z))) := by
  let c : TableCoordinate Alphabet (lagrangeQueryDictionary jStar) := ⟨⟨u, hu⟩, fun r => σ r⟩
  rw [maskedSelectorEntryLinear_apply, BlockSummaryLayout.entries, dite_eq_left hu]
  apply (stageFieldBasis jStar).equivFun.injective
  funext i
  change ((stageFieldBasis jStar).equivFun
    (layout.read ((S p ν).summarize
      (task.maskedTable hD diamond (lagrangeQueryDictionary j) κ x)) c)) i = _
  rw [BlockSummaryLayout.read, LinearEquiv.apply_symm_apply, eval_pathEntryPlan hc hd]
  apply (hs p ν).1 c i _ z hshared
  funext r
  exact congrFun hterminal r.val

/-- Pack position-letter assignments into one record. Duplicate agreeing assignments
are idempotent and unassigned letters have code zero. -/
def packedAssignmentWord (bits : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest => (p.2 <<< (bits * p.1)) ||| packedAssignmentWord bits rest

/-- The assignment array stores a position followed by its letter code. -/
def packedAssignmentWords (pairs : List (ℕ × ℕ)) : List ℕ :=
  pairs.flatMap fun p => [p.1, p.2]

@[simp] theorem packedAssignmentWords_length (pairs : List (ℕ × ℕ)) :
    (packedAssignmentWords pairs).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    change ([p.1, p.2] ++ packedAssignmentWords ps).length = 2 * (p :: ps).length
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

private def packAssignmentStep : Code Basis.standard 9 :=
  .seq (.op (.load 6 0)) <|
  .seq (.op (.bin .add 0 0 4)) <|
  .seq (.op (.load 7 0)) <|
  .seq (.op (.bin .add 0 0 4)) <|
  .seq (.op (.bin .mul 8 2 6)) <|
  .seq (.op (.bin .shiftLeft 7 7 8)) <|
  .seq (.op (.bin .or 3 3 7)) (.op (.bin .sub 1 1 4))

/-- Read a packed assignment array at register 0 with pair count 1 and bits per
letter in 2. The result is in register 3. The array and all other memory are read-only. -/
def packAssignmentCode : Code Basis.standard 9 :=
  .seq (.op (.const 3 0)) <| .seq (.op (.const 4 1)) <| .seq (.op (.const 5 0))
    (.loop (.lt 5 1) packAssignmentStep)

private theorem pack_assignment_bin {W L : ℕ} {x : Data 9} {f : BinOp} {d a b : Fin 9} {v : ℕ}
    (he : f.eval (x.regs a) (x.regs b) = v) (hf : Fits W v) :
    ExecBounded W L (.op (.bin f d a b)) x (x.set d v) 1 := by
  have h := ExecBounded.bin (d := d) (L := L) (he.symm ▸ hf)
  rw [he] at h
  exact h

private theorem pack_assignment_step_exec {W L base bits count acc : ℕ} {x : Data 9}
    (p : ℕ × ℕ) (hptr : x.regs 0 = base) (hcount : x.regs 1 = count + 1)
    (hbits : x.regs 2 = bits) (hacc : x.regs 3 = acc)
    (hone : x.regs 4 = 1) (hzero : x.regs 5 = 0)
    (hpos : x.mem base = p.1) (hletter : x.mem (base + 1) = p.2)
    (haddr : Fits W (base + 2)) (hcountFit : Fits W count) (hL : base + 2 ≤ L)
    (hshift : Fits W (bits * p.1)) (hword : Fits W (p.2 <<< (bits * p.1)))
    (haccFit : Fits W acc) :
    ∃ y, ExecBounded W L packAssignmentStep x y 8 ∧
      y.regs 0 = base + 2 ∧ y.regs 1 = count ∧ y.regs 2 = bits ∧
      y.regs 3 = acc ||| (p.2 <<< (bits * p.1)) ∧ y.regs 4 = 1 ∧ y.regs 5 = 0 ∧ y.mem = x.mem := by
  let a := x.set 6 p.1
  let b := a.set 0 (base + 1)
  let c := b.set 7 p.2
  let d := c.set 0 (base + 2)
  let e := d.set 8 (bits * p.1)
  let f := e.set 7 (p.2 <<< (bits * p.1))
  let g := f.set 3 (acc ||| (p.2 <<< (bits * p.1)))
  let y := g.set 1 count
  have ha : ExecBounded (B := Basis.standard) W L (.op (.load 6 0)) x a 1 := by
    simpa only [a, hptr, hpos] using (ExecBounded.load (B := Basis.standard)
      (w := W) (x := x) (d := 6) (a := 0) (hptr.symm ▸ (show base < L by omega)))
  have hb : ExecBounded W L (.op (.bin .add 0 0 4)) a b 1 :=
    pack_assignment_bin (by simp [a, Data.set, BinOp.eval, hptr, hone]) (haddr.of_le (by omega))
  have hbPtr : b.regs 0 = base + 1 := by simp [b, Data.set]
  have hc : ExecBounded (B := Basis.standard) W L (.op (.load 7 0)) b c 1 := by
    simpa only [c, hbPtr, show b.mem = x.mem from rfl, hletter] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := b) (d := 7) (a := 0)
        (hbPtr.symm ▸ (show base + 1 < L by omega)))
  have hd : ExecBounded W L (.op (.bin .add 0 0 4)) c d 1 :=
    pack_assignment_bin (by simp [c, b, a, Data.set, BinOp.eval, hone]) haddr
  have he : ExecBounded W L (.op (.bin .mul 8 2 6)) d e 1 :=
    pack_assignment_bin (by simp [d, c, b, a, Data.set, BinOp.eval, hbits]) hshift
  have hf : ExecBounded W L (.op (.bin .shiftLeft 7 7 8)) e f 1 :=
    pack_assignment_bin (by simp [e, d, c, Data.set, BinOp.eval]) hword
  have hg : ExecBounded W L (.op (.bin .or 3 3 7)) f g 1 :=
    pack_assignment_bin (by simp [f, e, d, c, b, a, Data.set, BinOp.eval, hacc])
      (Nat.or_lt_two_pow haccFit hword)
  have hy : ExecBounded W L (.op (.bin .sub 1 1 4)) g y 1 :=
    pack_assignment_bin (by simp [g, f, e, d, c, b, a, Data.set, BinOp.eval, hcount, hone]) hcountFit
  refine ⟨y, ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hy)))))), ?_⟩
  simp [y, g, f, e, d, c, b, a, Data.set, hbits, hone, hzero]

private theorem pack_assignment_loop_exec {W L base bits acc : ℕ} {x : Data 9}
    (pairs : List (ℕ × ℕ)) (hptr : x.regs 0 = base) (hcount : x.regs 1 = pairs.length)
    (hbits : x.regs 2 = bits) (hacc : x.regs 3 = acc)
    (hone : x.regs 4 = 1) (hzero : x.regs 5 = 0)
    (hmem : Block.HoldsList base (packedAssignmentWords pairs) x.mem)
    (hfit : Fits W (base + 2 * pairs.length)) (hL : base + 2 * pairs.length ≤ L)
    (hpairs : ∀ p ∈ pairs, Fits W (bits * p.1) ∧ Fits W (p.2 <<< (bits * p.1)))
    (haccFit : Fits W acc) :
    ∃ y, ExecBounded W L (.loop (.lt 5 1) packAssignmentStep) x y (10 * pairs.length + 2) ∧
      y.regs 3 = acc ||| packedAssignmentWord bits pairs ∧ y.mem = x.mem := by
  induction pairs generalizing x base acc with
  | nil =>
    have hc : ¬(Cond.lt (5 : Fin 9) 1).Holds x := by simp [Cond.holds_lt, hzero, hcount]
    exact ⟨x, by simpa using ExecBounded.loop_exit hc, by simp [hacc, packedAssignmentWord], rfl⟩
  | cons p ps ih =>
    have hc : (Cond.lt (5 : Fin 9) 1).Holds x := by simp [Cond.holds_lt, hzero, hcount]
    have hm : Block.HoldsList base ([p.1, p.2] ++ packedAssignmentWords ps) x.mem := hmem
    obtain ⟨hmPair, hmRest⟩ := Block.holdsList_append_iff.mp hm
    obtain ⟨hpShift, hpWord⟩ := hpairs p List.mem_cons_self
    have hfirst : base + 2 ≤ base + 2 * (p :: ps).length := by
      simp only [List.length_cons]
      omega
    have hlen : ps.length ≤ base + 2 * (p :: ps).length := by
      simp only [List.length_cons]
      omega
    obtain ⟨a, ha, haPtr, haCount, haBits, haAcc, haOne, haZero, haMem⟩ :=
      pack_assignment_step_exec p hptr hcount hbits hacc hone hzero
        (by simpa using hmPair.get 0 (by simp)) (by simpa using hmPair.get 1 (by simp))
        (hfit.of_le hfirst) (hfit.of_le hlen)
        (hfirst.trans hL) hpShift hpWord haccFit
    have hend : base + 2 + 2 * ps.length = base + 2 * (p :: ps).length := by simp; omega
    obtain ⟨y, hy, hyAcc, hyMem⟩ := ih haPtr haCount haBits haAcc haOne haZero
      (haMem.symm ▸ hmRest) (hend ▸ hfit) (hend ▸ hL)
      (fun q hq => hpairs q (List.mem_cons_of_mem _ hq)) (Nat.or_lt_two_pow haccFit hpWord)
    refine ⟨y, (ExecBounded.loop_iter hc ha hy).mono (by simp only [List.length_cons]; omega), ?_, hyMem.trans haMem⟩
    simpa only [packedAssignmentWord, Nat.or_assoc] using hyAcc

/-- Bounded read-only packing from a runtime array with an arbitrary number of pairs. -/
theorem pack_assignment_code_execBounded {W L base bits : ℕ} {x : Data 9}
    (pairs : List (ℕ × ℕ)) (hW : 0 < W) (hptr : x.regs 0 = base)
    (hcount : x.regs 1 = pairs.length) (hbits : x.regs 2 = bits)
    (hmem : Block.HoldsList base (packedAssignmentWords pairs) x.mem)
    (hfit : Fits W (base + 2 * pairs.length)) (hL : base + 2 * pairs.length ≤ L)
    (hpairs : ∀ p ∈ pairs, Fits W (bits * p.1) ∧ Fits W (p.2 <<< (bits * p.1))) :
    ∃ y, ExecBounded W L packAssignmentCode x y (10 * pairs.length + 5) ∧
      y.regs 3 = packedAssignmentWord bits pairs ∧ y.mem = x.mem := by
  let a := x.set 3 0
  let b := a.set 4 1
  let c := b.set 5 0
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 3 0)) x a 1 :=
    ExecBounded.const (fits_zero W)
  have hb : ExecBounded (B := Basis.standard) W L (.op (.const 4 1)) a b 1 :=
    ExecBounded.const (fits_one hW.ne')
  have hc : ExecBounded (B := Basis.standard) W L (.op (.const 5 0)) b c 1 :=
    ExecBounded.const (fits_zero W)
  obtain ⟨y, hy, hyAcc, hyMem⟩ := pack_assignment_loop_exec pairs
    (show c.regs 0 = base by simp [c, b, a, Data.set, hptr])
    (show c.regs 1 = pairs.length by simp [c, b, a, Data.set, hcount])
    (show c.regs 2 = bits by simp [c, b, a, Data.set, hbits])
    (show c.regs 3 = 0 by simp [c, b, a, Data.set])
    (show c.regs 4 = 1 by simp [c, b, Data.set])
    (show c.regs 5 = 0 by simp [c, Data.set]) hmem hfit hL hpairs (fits_zero W)
  exact ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono (by omega), by simpa using hyAcc, hyMem⟩

private theorem assignment_shift_testBit {bits p b : ℕ} (hb : b < bits)
    (q : ℕ × ℕ) (hq : q.2 < 2 ^ bits) :
    (q.2 <<< (bits * q.1)).testBit (bits * p + b) = (decide (q.1 = p) && q.2.testBit b) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy q.1 p with hlt | hEq | hgt
  · have hsep := Nat.mul_le_mul_left bits (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hsep
    have hfar : bits ≤ bits * p + b - bits * q.1 := by omega
    have hz := Nat.testBit_eq_false_of_lt (hq.trans_le (Nat.pow_le_pow_right two_pos hfar))
    simp [hlt.ne, hz]
  · have hw : bits * q.1 ≤ bits * p + b := by rw [hEq]; omega
    simp [hEq]
  · have hsep := Nat.mul_le_mul_left bits (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at hsep
    have hn : ¬bits * q.1 ≤ bits * p + b := by omega
    simp [hn, hgt.ne.symm]

private theorem assignment_digit_testBit {bits p b : ℕ} (hb : b < bits)
    (pairs : List (ℕ × ℕ)) (hfits : ∀ q ∈ pairs, q.2 < 2 ^ bits) :
    (recordDigit (packedAssignmentWord bits pairs) bits p).testBit b =
      pairs.any fun q => decide (q.1 = p) && q.2.testBit b := by
  rw [record_digit_eq_div_mod, ← pow_mul, ← Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show decide (b < bits) = true by simp [hb]]
  simp only [Bool.true_and]
  induction pairs with
  | nil => simp [packedAssignmentWord]
  | cons q qs ih =>
    rw [packedAssignmentWord, Nat.testBit_or, List.any_cons,
      assignment_shift_testBit hb q (hfits q List.mem_cons_self)]
    rw [ih (fun q hq => hfits q (List.mem_cons_of_mem _ hq))]

/-- If all assignments to a position agree, the packed word carries that letter at
the position. Positions without an assignment carry zero. -/
theorem packed_assignment_digit {bits p d : ℕ} (pairs : List (ℕ × ℕ))
    (hfits : ∀ q ∈ pairs, q.2 < 2 ^ bits) (hd : (p, d) ∈ pairs)
    (hagree : ∀ q ∈ pairs, q.1 = p → q.2 = d) :
    recordDigit (packedAssignmentWord bits pairs) bits p = d := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < bits
  · rw [assignment_digit_testBit hb pairs hfits]
    cases hh : d.testBit b with
    | false =>
      apply Bool.eq_false_iff.mpr
      intro he
      obtain ⟨q, hq, hbit⟩ := List.any_eq_true.mp he
      have hqpos : q.1 = p := by
        by_contra hn
        simp [hn] at hbit
      simp [hagree q hq hqpos, hh] at hbit
    | true =>
      exact List.any_eq_true.mpr ⟨(p, d), hd, by simp [hh]⟩
  · have hpow := Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hb)
    rw [Nat.testBit_eq_false_of_lt ((record_digit_lt _ _ _).trans_le hpow),
      Nat.testBit_eq_false_of_lt ((hfits (p, d) hd).trans_le hpow)]

/-- Every assigned code fits in the packed record when the record fits in a RAM word. -/
theorem packed_assignment_args_fit {W bits width : ℕ} (hwidth : bits * width ≤ W)
    (p : ℕ × ℕ) (hpos : p.1 < width) (hval : p.2 < 2 ^ bits) :
    Fits W (bits * p.1) ∧ Fits W (p.2 <<< (bits * p.1)) := by
  have hlo := (Nat.mul_le_mul_left bits hpos.le).trans hwidth
  have hhi := (Nat.mul_le_mul_left bits (Nat.succ_le_of_lt hpos)).trans hwidth
  rw [Nat.mul_succ] at hhi
  refine ⟨(show Fits W W from Nat.lt_two_pow_self).of_le hlo, ?_⟩
  rw [Nat.shiftLeft_eq]
  exact (Nat.mul_lt_mul_of_pos_right hval (Nat.two_pow_pos _)).trans_le
    (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))

private theorem packed_assignment_word_fit {bits width : ℕ} (pairs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ pairs, p.1 < width) (hdigit : ∀ p ∈ pairs, p.2 < 2 ^ bits) :
    Fits (bits * width) (packedAssignmentWord bits pairs) := by
  induction pairs with
  | nil => exact fits_zero _
  | cons p ps ih =>
    exact Nat.or_lt_two_pow
      ((packed_assignment_args_fit le_rfl p (hpos p List.mem_cons_self) (hdigit p List.mem_cons_self)).2)
      (ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) (fun q hq => hdigit q (List.mem_cons_of_mem _ hq)))

/-- The single-terminal assignment list determines an encoded parent word that
agrees with both the shared letters and all selected terminal letters. -/
theorem packed_terminal_assignment_extension {Alphabet : Type} {j jStar m : ℕ}
    (letter : Alphabet ≃ Fin (2 ^ m))
    {labels : TruncationLabels j jStar} (p : TabulationPair Alphabet labels)
    (ν : Fin (truncationBlocks j jStar)) (σ : Fin (lagrangeWidth jStar) → Alphabet)
    (positions : ℕ → ℕ)
    (hgeom : ∀ i : Fin (lagrangeWidth jStar),
      positions i.val = ((labels.path p.1).terminalEmbedding ν i).val)
    (hconsistent : wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 σ) :
    let path := labels.path p.1
    let pairs := regionAssignments positions (recordCode letter σ).val (recordPositionMask path.sharedPositions)
      (packedSharedCode letter path.sharedPositions p.2).val m (lagrangeWidth jStar) (lagrangeWidth j)
    ∃ z : Fin (lagrangeWidth j) → Alphabet,
      (recordCode letter z).val = packedAssignmentWord m pairs ∧
      (fun r : path.sharedPositions => z r) = p.2 ∧ z ∘ path.terminalEmbedding ν = σ := by
  let path := labels.path p.1
  let mask := recordPositionMask path.sharedPositions
  let shared := (packedSharedCode letter path.sharedPositions p.2).val
  let terminal := (recordCode letter σ).val
  let pairs := regionAssignments positions terminal mask shared m (lagrangeWidth jStar) (lagrangeWidth j)
  have hpos (q : ℕ × ℕ) (hq : q ∈ pairs) : q.1 < lagrangeWidth j := by
    rcases mem_region_assignments.mp hq with ⟨i, hi, rfl⟩ | ⟨k, hk, -, rfl⟩
    · rw [hgeom ⟨i, hi⟩]
      exact (path.terminalEmbedding ν ⟨i, hi⟩).isLt
    · exact hk
  have hbits (q : ℕ × ℕ) (hq : q ∈ pairs) : q.2 < 2 ^ m := by
    rcases mem_region_assignments.mp hq with ⟨i, _, rfl⟩ | ⟨k, _, _, rfl⟩ <;> exact record_digit_lt ..
  let witness := completeWord (letter.symm ⟨0, Nat.two_pow_pos _⟩) p.2 (path.terminalEmbedding ν) σ
  have hWShared : (fun r : path.sharedPositions => witness r) = p.2 := completeWord_shared ..
  have hWTerminal : (fun r => witness (path.terminalEmbedding ν r)) = σ :=
    completeWord_active _ _ _ _ hconsistent
  have hshared_digit (r : path.sharedPositions) :
      recordDigit shared m (sharedRank mask r.val.val) = (letter (p.2 r)).val := by
    change recordDigit (packedSharedCode letter path.sharedPositions p.2).val m
      (sharedRank (recordPositionMask path.sharedPositions) r.val.val) = _
    unfold packedSharedCode
    rw [shared_rank_position_mask, record_digit_code]
    simp
  have hagree (q : ℕ × ℕ) (hq : q ∈ pairs) :
      q.2 = (letter (witness ⟨q.1, hpos q hq⟩)).val := by
    rcases mem_region_assignments.mp hq with ⟨i, hi, he⟩ | ⟨k, hk, hm, he⟩
    · have hp : (⟨q.1, hpos q hq⟩ : Fin (lagrangeWidth j)) = path.terminalEmbedding ν ⟨i, hi⟩ :=
        Fin.ext ((congrArg Prod.fst he).symm.trans (hgeom ⟨i, hi⟩))
      rw [hp, congrFun hWTerminal ⟨i, hi⟩, ← congrArg Prod.snd he]
      exact record_digit_code letter σ ⟨i, hi⟩
    · let r : path.sharedPositions := ⟨⟨k, hk⟩, (record_position_mask_testBit _ _).1 hm⟩
      have hp : (⟨q.1, hpos q hq⟩ : Fin (lagrangeWidth j)) = r.val :=
        Fin.ext (congrArg Prod.fst he).symm
      rw [hp, congrFun hWShared r, ← congrArg Prod.snd he]
      exact hshared_digit r
  let z := (recordCode (w := lagrangeWidth j) letter).symm
    ⟨packedAssignmentWord m pairs, packed_assignment_word_fit pairs hpos hbits⟩
  have hzCode : (recordCode letter z).val = packedAssignmentWord m pairs :=
    congrArg Fin.val ((recordCode (w := lagrangeWidth j) letter).apply_symm_apply _)
  have hz_at (r : Fin (lagrangeWidth j)) (hr : (r.val, (letter (witness r)).val) ∈ pairs) : z r = witness r := by
    apply letter.injective
    apply Fin.ext
    rw [← record_digit_code letter z r, hzCode]
    apply packed_assignment_digit pairs hbits hr
    intro q hq hqpos
    rw [hagree q hq, show (⟨q.1, hpos q hq⟩ : Fin (lagrangeWidth j)) = r from Fin.ext hqpos]
  refine ⟨z, hzCode, ?_, ?_⟩
  · funext r
    rw [hz_at r.val ?_, congrFun hWShared r]
    apply mem_region_assignments.mpr
    exact Or.inr ⟨r.val.val, r.val.isLt, (record_position_mask_testBit _ _).2 r.property,
      congrArg (Prod.mk r.val.val) ((hshared_digit r).trans (congrArg (fun a => (letter a).val) (congrFun hWShared r).symm))⟩
  · funext i
    change z (path.terminalEmbedding ν i) = σ i
    rw [hz_at _ ?_, congrFun hWTerminal i]
    apply mem_region_assignments.mpr
    exact Or.inl ⟨i.val, i.isLt, Prod.ext (hgeom i)
      ((record_digit_code letter σ i).trans (congrArg (fun a => (letter a).val) (congrFun hWTerminal i).symm))⟩

end DesignPIR.Lib.TreeServers
