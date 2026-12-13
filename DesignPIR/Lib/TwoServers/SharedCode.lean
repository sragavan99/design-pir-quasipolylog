import DesignPIR.Lib.RamKit.Encoding
import DesignPIR.Lib.Summaries.DecodePathModel
import DesignPIR.Lib.TwoClient.Stage
import DesignPIR.Lib.TwoBuild.AddressFacts
import DesignPIR.Lib.TwoServers.RecordFold
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Expand and project a shared binary word -/

namespace DesignPIR.Lib.TwoServers

open Cslib.WordRAM RamKit Finset

/-- The number of selected positions below the scan index. -/
def sharedPrefixCount (mask : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => sharedPrefixCount mask i + wordBit mask i

/-- Read a compact shared digit at its ambient position. Positions outside the shared mask
have digit zero. -/
def sharedDigit (mask gamma i : ℕ) : ℕ :=
  (gamma >>> sharedPrefixCount mask i) &&& wordBit mask i

/-- Expand the first `i` ambient positions from the compact shared word. -/
def expandedSharedWord (mask gamma : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => expandedSharedWord mask gamma i + sharedDigit mask gamma i * 2 ^ i

/-- Compact the expanded word on the answer positions encountered in the first `i` positions. -/
def projectedSharedWord (mask answer gamma : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => projectedSharedWord mask answer gamma i +
      (sharedDigit mask gamma i &&& wordBit answer i) * 2 ^ sharedPrefixCount answer i

private theorem shared_prefix_count_le (mask i : ℕ) : sharedPrefixCount mask i ≤ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [sharedPrefixCount]
    have := word_bit_lt mask i
    omega

private theorem bit_and_le_one {x b : ℕ} (hb : b ≤ 1) : x &&& b ≤ 1 :=
  Nat.and_le_right.trans hb

private theorem shared_digit_le (mask gamma i : ℕ) : sharedDigit mask gamma i ≤ 1 :=
  bit_and_le_one (Nat.le_of_lt_succ (word_bit_lt mask i))

private theorem expanded_shared_word_lt (mask gamma i : ℕ) : expandedSharedWord mask gamma i < 2 ^ i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    have hm : sharedDigit mask gamma i * 2 ^ i ≤ 1 * 2 ^ i :=
      Nat.mul_le_mul_right _ (shared_digit_le mask gamma i)
    rw [one_mul] at hm
    rw [expandedSharedWord, pow_succ]
    omega

private theorem projected_shared_word_lt (mask answer gamma i : ℕ) :
    projectedSharedWord mask answer gamma i < 2 ^ sharedPrefixCount answer i := by
  induction i with
  | zero => exact Nat.zero_lt_one
  | succ i ih =>
    have hd := word_bit_lt answer i
    by_cases hb : wordBit answer i = 0
    · simpa only [projectedSharedWord, sharedPrefixCount, hb, Nat.and_zero,
        zero_mul, add_zero] using ih
    · have h1 : wordBit answer i = 1 := by omega
      have hm : (sharedDigit mask gamma i &&& wordBit answer i) * 2 ^ sharedPrefixCount answer i
          ≤ 2 ^ sharedPrefixCount answer i := by
        simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ sharedPrefixCount answer i)
          (bit_and_le_one (x := sharedDigit mask gamma i) (Nat.le_of_lt_succ hd))
      rw [sharedPrefixCount, h1, pow_succ, projectedSharedWord]
      omega

private def sharedScanSetup : Code Basis.standard 24 :=
  .seq (.op (.const 4 0)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 8 0)) <|
  .seq (.op (.const 9 0)) <|
  .op (.const 10 1)

private def sharedScanBody : Code Basis.standard 24 :=
  .seq (.op (.bin .shiftRight 11 1 7)) <|
  .seq (.op (.bin .and 11 11 10)) <|
  .seq (.op (.bin .shiftRight 12 2 7)) <|
  .seq (.op (.bin .and 12 12 10)) <|
  .seq (.op (.bin .shiftRight 13 3 8)) <|
  .seq (.op (.bin .and 13 13 11)) <|
  .seq (.op (.bin .shiftLeft 14 13 7)) <|
  .seq (.op (.bin .add 4 4 14)) <|
  .seq (.op (.bin .and 14 13 12)) <|
  .seq (.op (.bin .shiftLeft 14 14 9)) <|
  .seq (.op (.bin .add 5 5 14)) <|
  .seq (.op (.bin .add 8 8 11)) <|
  .seq (.op (.bin .add 9 9 12)) <|
  .op (.bin .add 7 7 10)

private def sharedFinish : Code Basis.standard 24 :=
  .seq (.op (.bin .shiftRight 13 3 8)) <|
  .branch (.eq 13 6) (.op (.const 6 1)) (.op (.const 6 0))

/-- Registers 0–3 supply the ambient width, shared mask, answer mask, and compact shared word.
Registers 4–6 return the expanded shared word, the compact answer word, and a flag for zero
padding above the shared positions. -/
def sharedCode : Code Basis.standard 24 :=
  .seq sharedScanSetup <|
  .seq (.loop (.lt 7 0) sharedScanBody) sharedFinish

private structure SharedScanState (w shared answer gamma : ℕ) (mem : ℕ → ℕ)
    (i : ℕ) (x : Data 24) : Prop where
  width : x.regs 0 = w
  sharedMask : x.regs 1 = shared
  answerMask : x.regs 2 = answer
  input : x.regs 3 = gamma
  expanded : x.regs 4 = expandedSharedWord shared gamma i
  projected : x.regs 5 = projectedSharedWord shared answer gamma i
  zero : x.regs 6 = 0
  sharedCount : x.regs 8 = sharedPrefixCount shared i
  answerCount : x.regs 9 = sharedPrefixCount answer i
  one : x.regs 10 = 1
  memory : x.mem = mem

private theorem shared_scan_body_exec {W w shared answer gamma : ℕ} {mem : ℕ → ℕ} {x : Data 24}
    (hW : w ≤ W) (hw : Fits W w) (hone : Fits W 1)
    (hshared : Fits W shared) (hanswer : Fits W answer) (hgamma : Fits W gamma)
    (hi : x.regs 7 < w) (hx : SharedScanState w shared answer gamma mem (x.regs 7) x) :
    ∃ y, ExecWithin W sharedScanBody x y 14 ∧
      SharedScanState w shared answer gamma mem (x.regs 7 + 1) y ∧
      y.regs 7 = x.regs 7 + 1 := by
  let i := x.regs 7
  let s := sharedPrefixCount shared i
  let a := sharedPrefixCount answer i
  let bs := wordBit shared i
  let ba := wordBit answer i
  let digit := sharedDigit shared gamma i
  let piece := digit * 2 ^ i
  let retained := digit &&& ba
  let piece' := retained * 2 ^ a
  have hiW : i < W := hi.trans_le hW
  have haW : a < W := (shared_prefix_count_le _ _).trans_lt hiW
  have hfit_s : Fits W (shared >>> i) := hshared.of_le (Nat.shiftRight_le ..)
  have hfit_a : Fits W (answer >>> i) := hanswer.of_le (Nat.shiftRight_le ..)
  have hfit_gamma : Fits W (gamma >>> s) := hgamma.of_le (Nat.shiftRight_le ..)
  have hfit_bs : Fits W bs := hone.of_le (Nat.le_of_lt_succ (word_bit_lt _ _))
  have hfit_ba : Fits W ba := hone.of_le (Nat.le_of_lt_succ (word_bit_lt _ _))
  have hdigit := shared_digit_le shared gamma i
  have hfit_digit : Fits W digit := hone.of_le hdigit
  have hretained : retained ≤ 1 := bit_and_le_one (Nat.le_of_lt_succ (word_bit_lt _ _))
  have hfit_retained : Fits W retained := hone.of_le hretained
  have hfit_piece : Fits W piece := by
    exact ((show piece ≤ 2 ^ i by simpa only [one_mul] using Nat.mul_le_mul_right _ hdigit).trans_lt
      (Nat.pow_lt_pow_right (by decide) hiW))
  have hfit_piece' : Fits W piece' := by
    exact ((show piece' ≤ 2 ^ a by simpa only [one_mul] using Nat.mul_le_mul_right _ hretained).trans_lt
      (Nat.pow_lt_pow_right (by decide) haW))
  have hfit_expanded : Fits W (expandedSharedWord shared gamma (i + 1)) :=
    (expanded_shared_word_lt ..).trans_le (Nat.pow_le_pow_right two_pos hiW)
  have hfit_projected : Fits W (projectedSharedWord shared answer gamma (i + 1)) :=
    (projected_shared_word_lt ..).trans_le (Nat.pow_le_pow_right two_pos
      ((shared_prefix_count_le _ _).trans hiW))
  have hfit_s' : Fits W (sharedPrefixCount shared (i + 1)) :=
    hw.of_le ((shared_prefix_count_le _ _).trans hi)
  have hfit_a' : Fits W (sharedPrefixCount answer (i + 1)) :=
    hw.of_le ((shared_prefix_count_le _ _).trans hi)
  have hfit_i : Fits W (i + 1) := hw.of_le hi
  let z := (((x.set 11 bs).set 12 ba).set 13 digit).set 14 piece'
  let y := ((((z.set 4 (expandedSharedWord shared gamma (i + 1))).set 5
    (projectedSharedWord shared answer gamma (i + 1))).set 8 (sharedPrefixCount shared (i + 1))).set 9
      (sharedPrefixCount answer (i + 1))).set 7 (i + 1)
  refine ⟨y, ?_, ⟨hx.width, hx.sharedMask, hx.answerMask, hx.input, rfl, rfl, hx.zero, rfl, rfl,
    hx.one, hx.memory⟩, rfl⟩
  have h11 : (shared >>> i) &&& 1 = bs := rfl
  have h12 : (answer >>> i) &&& 1 = ba := rfl
  have h13 : (gamma >>> s) &&& bs = digit := rfl
  have h14 : digit <<< i = piece := Nat.shiftLeft_eq _ _
  have h14' : retained <<< a = piece' := Nat.shiftLeft_eq _ _
  have he : expandedSharedWord shared gamma i + piece = expandedSharedWord shared gamma (i + 1) := rfl
  have hp : projectedSharedWord shared answer gamma i + piece' =
      projectedSharedWord shared answer gamma (i + 1) := rfl
  have hs : s + bs = sharedPrefixCount shared (i + 1) := rfl
  have ha : a + ba = sharedPrefixCount answer (i + 1) := rfl
  have hi' : x.regs 7 = i := rfl
  have hx8 : x.regs 8 = s := hx.sharedCount
  have hx9 : x.regs 9 = a := hx.answerCount
  unfold sharedScanBody
  wram_exec [hi', hx.sharedMask, hx.answerMask, hx.input, hx.one, hx8, hx9, hx.expanded,
    hx.projected, h11, h12, h13, h14, h14', he, hp, hs, ha, hfit_s, hfit_a, hfit_gamma, hfit_bs,
    hfit_ba, hfit_digit, hfit_retained, hfit_piece, hfit_piece', hfit_expanded, hfit_projected,
    hfit_s', hfit_a', hfit_i, retained]
  ext r
  · fin_cases r <;> rfl
  · rfl

private theorem shared_finish_exec {W w shared answer gamma : ℕ} {mem : ℕ → ℕ} {x : Data 24}
    (hone : Fits W 1) (hgamma : Fits W gamma) (hx : SharedScanState w shared answer gamma mem w x) :
    ∃ y, ExecWithin W sharedFinish x y 4 ∧
      y.regs 6 = (if gamma < 2 ^ sharedPrefixCount shared w then 1 else 0) ∧ y.mem = mem := by
  let tail := gamma >>> sharedPrefixCount shared w
  let z := x.set 13 tail
  have htail : Fits W tail := hgamma.of_le (Nat.shiftRight_le ..)
  have hz : ExecWithin W (.op (.bin .shiftRight 13 3 8)) x z 1 := by
    wram_exec [hx.input, hx.sharedCount, htail]
  have htest : (Cond.eq 13 6).Holds z ↔ gamma < 2 ^ sharedPrefixCount shared w := by
    change tail = x.regs 6 ↔ _
    rw [hx.zero]
    change (gamma >>> sharedPrefixCount shared w) = 0 ↔ _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)
  by_cases hg : gamma < 2 ^ sharedPrefixCount shared w
  · let y := z.set 6 1
    have hy : ExecWithin (B := Basis.standard) W (.op (.const 6 1)) z y 1 :=
      ExecWithin.const hone
    exact ⟨y, (hz.seq (ExecWithin.branch_pos (htest.mpr hg) hy)).mono (by decide), (ite_eq_left hg).symm, hx.memory⟩
  · let y := z.set 6 0
    have hy : ExecWithin (B := Basis.standard) W (.op (.const 6 0)) z y 1 :=
      ExecWithin.const (hone.of_le (by decide))
    exact ⟨y, hz.seq (ExecWithin.branch_neg (fun h => hg (htest.mp h)) hy),
      (ite_eq_right hg).symm, hx.memory⟩

/-- A single scan of the ambient positions expands and projects the compact word. Every operand
fits at width `W` when the input words fit and the ambient width is at most `W`. -/
theorem shared_code_exec_with_count {W w : ℕ} (x : Data 24) (hxw : x.regs 0 = w)
    (hW : w ≤ W) (hw : Fits W w) (hone : Fits W 1)
    (hshared : Fits W (x.regs 1)) (hanswer : Fits W (x.regs 2)) (hgamma : Fits W (x.regs 3)) :
    ∃ y, ExecWithin W sharedCode x y (16 * w + 13) ∧
      y.regs 4 = expandedSharedWord (x.regs 1) (x.regs 3) w ∧
      y.regs 5 = projectedSharedWord (x.regs 1) (x.regs 2) (x.regs 3) w ∧
      y.regs 6 = (if x.regs 3 < 2 ^ sharedPrefixCount (x.regs 1) w then 1 else 0) ∧
      y.mem = x.mem ∧ (∀ i : Fin 24, i.val < 4 → y.regs i = x.regs i) ∧
      y.regs 9 = sharedPrefixCount (x.regs 2) w := by
  let z := ((((((x.set 4 0).set 5 0).set 6 0).set 7 0).set 8 0).set 9 0).set 10 1
  have hzero : Fits W 0 := hone.of_le (by decide)
  have hz : ExecWithin W sharedScanSetup x z 7 := by
    unfold sharedScanSetup
    wram_exec [hzero, hone]
  let P := SharedScanState w (x.regs 1) (x.regs 2) (x.regs 3) x.mem
  have hs : P (z.regs 7) z := ⟨hxw, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, ha, hsa, _⟩ := ExecWithin.loop_count (index := 7) (limit := 0)
    (body := sharedScanBody) (N := w) (T := 14) P (fun _ h => h.width)
    (fun _ h hi => shared_scan_body_exec hW hw hone hshared hanswer hgamma hi h)
    (x := z) (Nat.zero_le w) hs
  obtain ⟨y, hy, hflag, hm⟩ := shared_finish_exec hone hgamma hsa
  have hrun : ExecWithin W sharedCode x y (16 * w + 13) :=
    (hz.seq (ha.seq hy)).mono (by change 7 + ((w - 0) * (14 + 2) + 2 + 4) ≤ _; omega)
  refine ⟨y, hrun, (hy.regs_eq (by decide)).trans hsa.expanded,
    (hy.regs_eq (by decide)).trans hsa.projected, hflag, hm, ?_,
    (hy.regs_eq (by decide)).trans hsa.answerCount⟩
  intro i hi
  fin_cases i <;> first | exact hrun.regs_eq (by decide) | contradiction

/-- The expanded and projected words with the padding flag, preserving memory and the inputs. -/
theorem shared_code_exec {W w : ℕ} (x : Data 24) (hxw : x.regs 0 = w)
    (hW : w ≤ W) (hw : Fits W w) (hone : Fits W 1)
    (hshared : Fits W (x.regs 1)) (hanswer : Fits W (x.regs 2)) (hgamma : Fits W (x.regs 3)) :
    ∃ y, ExecWithin W sharedCode x y (16 * w + 13) ∧
      y.regs 4 = expandedSharedWord (x.regs 1) (x.regs 3) w ∧
      y.regs 5 = projectedSharedWord (x.regs 1) (x.regs 2) (x.regs 3) w ∧
      y.regs 6 = (if x.regs 3 < 2 ^ sharedPrefixCount (x.regs 1) w then 1 else 0) ∧
      y.mem = x.mem ∧ ∀ i : Fin 24, i.val < 4 → y.regs i = x.regs i := by
  obtain ⟨y, hy, he, hp, hf, hm, hframe, _⟩ :=
    shared_code_exec_with_count x hxw hW hw hone hshared hanswer hgamma
  exact ⟨y, hy, he, hp, hf, hm, hframe⟩

/-- A numeric membership mask describes a set exactly on the ambient positions. -/
def IsPositionMask {w : ℕ} (mask : ℕ) (S : Finset (Fin w)) : Prop :=
  ∀ p : Fin w, wordBit mask p.val = if p ∈ S then 1 else 0

private theorem test_bit_position_mask (positions : List ℕ) (i : ℕ) :
    (Summaries.positionMask positions).testBit i = decide (i ∈ positions) := by
  have h (acc : ℕ) :
      (positions.foldl (fun mask p => mask ||| (1 <<< p)) acc).testBit i =
        (acc.testBit i || decide (i ∈ positions)) := by
    induction positions generalizing acc with
    | nil => simp
    | cons p ps ih =>
      rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hp : i = p
      · simp [hp]
      · simp [hp, Ne.symm hp]
  simpa only [Summaries.positionMask, Nat.zero_testBit, Bool.false_or] using h 0

/-- The decoder's position-list mask satisfies the bitwise membership condition
when the list contains the positions of the set. -/
theorem is_position_mask_of_list {w : ℕ} {S : Finset (Fin w)} (positions : List ℕ)
    (hpositions : ∀ p : Fin w, p.val ∈ positions ↔ p ∈ S) :
    IsPositionMask (Summaries.positionMask positions) S := by
  intro p
  have h := test_bit_position_mask positions p.val
  rw [RamKit.test_bit_eq_decide_word_bit] at h
  by_cases hp : p ∈ S
  · have hin := (hpositions p).mpr hp
    simpa [hp, hin] using h
  · have hn : p.val ∉ positions := fun hin => hp ((hpositions p).mp hin)
    simp only [ite_eq_right hp]
    have hne : wordBit (Summaries.positionMask positions) p.val ≠ 1 := by simpa [hn] using h
    have hlt := word_bit_lt (Summaries.positionMask positions) p.val
    omega

/-- The standard two-server width supports one-word root masks and the scan counter. -/
theorem shared_root_width_fits {n W : ℕ} (hn : 2 ≤ n) (hW : logWidth 3 n ≤ W) :
    lagrangeWidth (firstTreeStage n) ≤ W ∧ Fits W (lagrangeWidth (firstTreeStage n)) := by
  have hpow : 2 ^ firstTreeStage n ≤ Nat.log 2 n + 1 := by
    have hc : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n).le
    rw [TwoClient.first_tree_stage_eq_log_clog hn]
    exact (Nat.pow_log_le_self _ (Nat.clog_pos (by decide) (by omega : 1 < n)).ne').trans hc
  have hw : lagrangeWidth (firstTreeStage n) ≤ W := by
    unfold lagrangeWidth logWidth at *
    rw [pow_succ]
    omega
  exact ⟨hw, hw.trans_lt Nat.lt_two_pow_self⟩

private def positionPrefix {w : ℕ} (S : Finset (Fin w)) (i : ℕ) : Finset (Fin w) :=
  S.filter fun p => p.val < i

private theorem position_prefix_succ {w : ℕ} (S : Finset (Fin w)) (p : Fin w) :
    positionPrefix S (p.val + 1) =
      if p ∈ S then insert p (positionPrefix S p.val) else positionPrefix S p.val := by
  ext q
  by_cases hq : q = p
  · subst q
    by_cases hp : p ∈ S <;> simp [positionPrefix, hp]
  · have hv : q.val ≠ p.val := fun h => hq (Fin.ext h)
    have he : q.val < p.val + 1 ↔ q.val < p.val := by omega
    by_cases hp : p ∈ S
    · simp only [positionPrefix, ite_eq_left hp, mem_filter, mem_insert, hq, false_or, he]
    · simp only [positionPrefix, ite_eq_right hp, mem_filter, he]

private theorem position_prefix_top {w : ℕ} (S : Finset (Fin w)) : positionPrefix S w = S :=
  filter_true_of_mem fun p _ => p.isLt

private theorem shared_prefix_count_eq_card {w mask : ℕ} {S : Finset (Fin w)}
    (hmask : IsPositionMask mask S) (i : ℕ) (hi : i ≤ w) :
    sharedPrefixCount mask i = (positionPrefix S i).card := by
  induction i with
  | zero => simp [sharedPrefixCount, positionPrefix]
  | succ i ih =>
    let p : Fin w := ⟨i, hi⟩
    have hbit : wordBit mask i = _ := hmask p
    have hprefix := position_prefix_succ S p
    change positionPrefix S (i + 1) =
      (if p ∈ S then insert p (positionPrefix S i) else positionPrefix S i) at hprefix
    rw [sharedPrefixCount, hprefix, ih (Nat.le_of_succ_le hi), hbit]
    by_cases hp : p ∈ S
    · simp [hp, card_insert_of_notMem (show p ∉ positionPrefix S i by simp [positionPrefix, p])]
    · simp [hp]

/-- A membership mask contains exactly as many selected positions as the set it represents. -/
theorem shared_prefix_count_eq_card_of_mask {w mask : ℕ} {S : Finset (Fin w)}
    (hmask : IsPositionMask mask S) : sharedPrefixCount mask w = S.card := by
  rw [shared_prefix_count_eq_card hmask w le_rfl, position_prefix_top]

private theorem position_prefix_order_iso {w : ℕ} (S : Finset (Fin w)) (i : Fin S.card) :
    (positionPrefix S (S.orderIsoOfFin rfl i).val.val).card = i.val := by
  let e := S.orderEmbOfFin rfl
  have he : positionPrefix S (e i).val = (Iio i).map e.toEmbedding := by
    ext p
    simp only [positionPrefix, mem_filter, mem_map, mem_Iio]
    constructor
    · rintro ⟨hp, hpi⟩
      let j := (S.orderIsoOfFin rfl).symm ⟨p, hp⟩
      have hj : e j = p :=
        congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨p, hp⟩)
      exact ⟨j, e.lt_iff_lt.mp (hj.symm ▸ (show p < e i from hpi)), hj⟩
    · rintro ⟨j, hji, rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl j, e.strictMono hji⟩
  change (positionPrefix S (e i).val).card = _
  rw [he, card_map, Fin.card_Iio]

private theorem binary_word_code_eq {w : ℕ} (S : Finset (Fin w)) (g : S → F2) :
    (TwoBuild.wordCode TwoBuild.binaryLetter S g).val =
      wordOfBits fun i => g (S.orderIsoOfFin rfl i) :=
  TwoBuild.wordCode_val (Alphabet := F2) TwoBuild.binaryLetter S g

/-- The pair-region code and the compact binary word use the same low-first digit order. -/
theorem shared_pair_word_eq {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (p : TabulationPair F2 labels) :
    TwoBuild.listCode (Summaries.sharedWordCode 1 TwoBuild.binaryLetter p) =
      (TwoBuild.wordCode TwoBuild.binaryLetter (labels.path p.1).sharedPositions p.2).val := by
  rw [TwoBuild.listCode_sharedWordCode]
  rfl

private theorem shared_digit_of_word_code {w mask : ℕ} {S : Finset (Fin w)}
    (hmask : IsPositionMask mask S) (g : S → F2) (p : Fin w) :
    sharedDigit mask (TwoBuild.wordCode TwoBuild.binaryLetter S g).val p.val =
      if hp : p ∈ S then (g ⟨p, hp⟩).val else 0 := by
  unfold sharedDigit
  rw [hmask p]
  by_cases hp : p ∈ S
  · let q : S := ⟨p, hp⟩
    let i := (S.orderIsoOfFin rfl).symm q
    have he : S.orderIsoOfFin rfl i = q := (S.orderIsoOfFin rfl).apply_symm_apply _
    have hi : sharedPrefixCount mask p.val = i.val := by
      rw [shared_prefix_count_eq_card hmask p.val p.isLt.le]
      simpa only [he] using position_prefix_order_iso S i
    rw [ite_eq_left hp, dite_eq_left hp, hi]
    change wordBit _ i.val = _
    rw [binary_word_code_eq, word_bit_word_of_bits, dite_eq_left i.isLt, he]
  · simp [hp]

private theorem expanded_shared_word_eq_sum (mask gamma i : ℕ) :
    expandedSharedWord mask gamma i = ∑ p ∈ range i, sharedDigit mask gamma p * 2 ^ p := by
  induction i with
  | zero => simp [expandedSharedWord]
  | succ i ih => rw [expandedSharedWord, sum_range_succ, ih]

/-- The expanded shared word is the ambient record with the shared values in their original
positions and zeros elsewhere. -/
theorem expanded_shared_word_of_word_code {w mask : ℕ} {S : Finset (Fin w)}
    (hmask : IsPositionMask mask S) (g : S → F2) :
    expandedSharedWord mask (TwoBuild.wordCode TwoBuild.binaryLetter S g).val w =
      wordOfBits (fun p : Fin w => if hp : p ∈ S then g ⟨p, hp⟩ else 0) := by
  unfold wordOfBits
  rw [expanded_shared_word_eq_sum, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro p _
  rw [shared_digit_of_word_code hmask g p]
  by_cases hp : p ∈ S <;> simp [hp]

private theorem projected_shared_word_eq_sum {w mask answer gamma : ℕ} {A : Finset (Fin w)}
    (hanswer : IsPositionMask answer A) (i : ℕ) (hi : i ≤ w) :
    projectedSharedWord mask answer gamma i =
      ∑ p ∈ positionPrefix A i, sharedDigit mask gamma p.val * 2 ^ (positionPrefix A p.val).card := by
  induction i with
  | zero => simp [projectedSharedWord, positionPrefix]
  | succ i ih =>
    let p : Fin w := ⟨i, hi⟩
    have hbit : wordBit answer i = _ := hanswer p
    have hprefix := position_prefix_succ A p
    change positionPrefix A (i + 1) =
      (if p ∈ A then insert p (positionPrefix A i) else positionPrefix A i) at hprefix
    rw [projectedSharedWord, hprefix, hbit, ih (Nat.le_of_succ_le hi)]
    by_cases hp : p ∈ A
    · simp only [ite_eq_left hp]
      rw [sum_insert (show p ∉ positionPrefix A i by simp [positionPrefix, p]),
        shared_prefix_count_eq_card hanswer i (Nat.le_of_succ_le hi)]
      rw [Nat.and_one_is_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (shared_digit_le _ _ _))]
      exact Nat.add_comm _ _
    · simp [hp]

/-- At canonical widths the compact result is the frozen word code of the restriction
to the answer set, with digits in increasing order. -/
theorem projected_shared_word_of_word_code {w mask answer : ℕ} {S A : Finset (Fin w)}
    (hshared : IsPositionMask mask S) (hanswer : IsPositionMask answer A) (hsub : A ⊆ S)
    (g : S → F2) :
    projectedSharedWord mask answer (TwoBuild.wordCode TwoBuild.binaryLetter S g).val w =
      (TwoBuild.wordCode TwoBuild.binaryLetter A (fun p => g ⟨p, hsub p.property⟩)).val := by
  rw [projected_shared_word_eq_sum hanswer w le_rfl, position_prefix_top, binary_word_code_eq A]
  unfold wordOfBits
  let e := A.orderIsoOfFin (k := A.card) rfl
  let f (p : A) := sharedDigit mask (TwoBuild.wordCode TwoBuild.binaryLetter S g).val p.val.val *
    2 ^ (positionPrefix A p.val.val).card
  change (∑ p ∈ A, sharedDigit mask (TwoBuild.wordCode TwoBuild.binaryLetter S g).val p.val *
    2 ^ (positionPrefix A p.val).card) = _
  rw [← sum_coe_sort A, ← e.toEquiv.sum_comp f]
  apply sum_congr rfl
  intro i _
  change sharedDigit mask (TwoBuild.wordCode TwoBuild.binaryLetter S g).val (e i).val.val *
    2 ^ (positionPrefix A (e i).val.val).card = _
  rw [shared_digit_of_word_code hshared, dite_eq_left (hsub (e i).property),
    position_prefix_order_iso]

private theorem word_bit_full_mask {w i : ℕ} (hi : i < w) :
    wordBit (2 ^ w - 1) i = 1 := by
  have h := Nat.testBit_two_pow_sub_one w i
  rw [test_bit_eq_decide_word_bit] at h
  simpa [hi] using h

/-- Using the full shared mask projects an ambient binary record onto the selected set. -/
theorem projected_shared_word_of_ambient_word {w answer : ℕ} {A : Finset (Fin w)}
    (hanswer : IsPositionMask answer A) (z : Bits w) :
    projectedSharedWord (2 ^ w - 1) answer (TwoBuild.bitCode z).val w =
      (TwoBuild.wordCode TwoBuild.binaryLetter A (fun p => z p)).val := by
  have hcount (i : ℕ) (hi : i ≤ w) : sharedPrefixCount (2 ^ w - 1) i = i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [sharedPrefixCount, ih (Nat.le_of_succ_le hi), word_bit_full_mask hi]
  have hdigit (p : Fin w) : sharedDigit (2 ^ w - 1) (TwoBuild.bitCode z).val p.val = (z p).val := by
    unfold sharedDigit
    rw [hcount p.val p.isLt.le, word_bit_full_mask p.isLt]
    change wordBit (TwoBuild.bitCode z).val p.val = _
    have hz : (TwoBuild.bitCode z).val = wordOfBits z := TwoBuild.bitCode_val z
    rw [hz, word_bit_word_of_bits, dite_eq_left p.isLt]
  rw [projected_shared_word_eq_sum hanswer w le_rfl, position_prefix_top, binary_word_code_eq A]
  unfold wordOfBits
  let e := A.orderIsoOfFin (k := A.card) rfl
  let f (p : A) := sharedDigit (2 ^ w - 1) (TwoBuild.bitCode z).val p.val.val *
    2 ^ (positionPrefix A p.val.val).card
  rw [← sum_coe_sort A, ← e.toEquiv.sum_comp f]
  apply sum_congr rfl
  intro i _
  change sharedDigit (2 ^ w - 1) (TwoBuild.bitCode z).val (e i).val.val *
    2 ^ (positionPrefix A (e i).val.val).card = _
  rw [hdigit, position_prefix_order_iso]

private theorem mask_word_of_bits {w mask : ℕ} {S : Finset (Fin w)}
    (hmask : IsPositionMask mask S) (z : Bits w) :
    wordOfBits z &&& mask = wordOfBits (fun p : Fin w => if p ∈ S then z p else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, test_bit_eq_decide_word_bit (wordOfBits z), word_bit_word_of_bits,
    test_bit_eq_decide_word_bit (wordOfBits fun p : Fin w => if p ∈ S then z p else 0),
    word_bit_word_of_bits]
  by_cases hi : i < w
  · rw [dite_eq_left hi, dite_eq_left hi, test_bit_eq_decide_word_bit mask, hmask ⟨i, hi⟩]
    by_cases hs : (⟨i, hi⟩ : Fin w) ∈ S <;> simp [hs]
  · simp [hi]

/-- Comparing a masked ambient record with the expanded shared word checks exactly the
canonical shared-word values of that record. -/
theorem record_mask_eq_expanded_iff {w mask : ℕ} {S : Finset (Fin w)}
    (hmask : IsPositionMask mask S) (g : S → F2) (z : Bits w) :
    (TwoBuild.bitCode z).val &&& mask =
      expandedSharedWord mask (TwoBuild.wordCode TwoBuild.binaryLetter S g).val w ↔
      (fun p : S => z p) = g := by
  have hz : (TwoBuild.bitCode z).val = wordOfBits z := TwoBuild.bitCode_val z
  rw [hz, mask_word_of_bits hmask z, expanded_shared_word_of_word_code hmask g]
  constructor
  · intro he
    funext p
    have hp := congrFun (word_of_bits_injective w he) p.val
    simpa only [ite_eq_left p.property, dite_eq_left p.property] using hp
  · intro he
    congr 1
    funext p
    by_cases hp : p ∈ S
    · simpa only [ite_eq_left hp, dite_eq_left hp] using congrFun he ⟨p, hp⟩
    · simp only [ite_eq_right hp, dite_eq_right hp]

/-- For a decoded path and its canonical shared code, the result feeds the frozen answer
coordinate directly. The expanded word supplies the corresponding test for canonical records. -/
theorem shared_code_exec_for_pair {W j jStar : ℕ} {labels : TruncationLabels j jStar}
    (hvalid : labels.Valid) (p : TabulationPair F2 labels) (x : Data 24)
    (hxw : x.regs 0 = lagrangeWidth j) (hW : lagrangeWidth j ≤ W)
    (hw : Fits W (lagrangeWidth j)) (hone : Fits W 1)
    (hsharedFit : Fits W (x.regs 1)) (hanswerFit : Fits W (x.regs 2)) (hgammaFit : Fits W (x.regs 3))
    (hshared : IsPositionMask (x.regs 1) (labels.path p.1).sharedPositions)
    (hanswer : IsPositionMask (x.regs 2) (labels.path p.1).answerSet)
    (hgamma : x.regs 3 = TwoBuild.listCode (Summaries.sharedWordCode 1 TwoBuild.binaryLetter p)) :
    ∃ y, ExecWithin W sharedCode x y (16 * lagrangeWidth j + 13) ∧
      (∀ z : Bits (lagrangeWidth j), (TwoBuild.bitCode z).val &&& x.regs 1 = y.regs 4 ↔
        (recordPair p.1 z).2 = p.2) ∧
      y.regs 5 = (TwoBuild.wordCode TwoBuild.binaryLetter (tabulationCoordinate hvalid p).1.val
        (tabulationCoordinate hvalid p).2).val ∧
      y.regs 6 = 1 ∧ y.mem = x.mem ∧ ∀ i : Fin 24, i.val < 4 → y.regs i = x.regs i := by
  obtain ⟨y, hy, hexpanded, hprojected, hflag, hmem, hframe⟩ :=
    shared_code_exec x hxw hW hw hone hsharedFit hanswerFit hgammaFit
  have hg := hgamma.trans (shared_pair_word_eq p)
  have hsub := (hvalid.path_valid p.1).answer_subset
  have hlt : x.regs 3 < 2 ^ sharedPrefixCount (x.regs 1) (lagrangeWidth j) := by
    rw [hg, shared_prefix_count_eq_card_of_mask hshared]
    exact Fin.isLt _
  refine ⟨y, hy, ?_, ?_, hflag.trans (ite_eq_left hlt), hmem, hframe⟩
  · intro z
    rw [hexpanded, hg]
    exact record_mask_eq_expanded_iff hshared p.2 z
  · rw [hprojected, hg]
    exact projected_shared_word_of_word_code hshared hanswer hsub p.2

end DesignPIR.Lib.TwoServers
