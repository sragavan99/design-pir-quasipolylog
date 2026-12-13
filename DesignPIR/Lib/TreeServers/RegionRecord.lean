import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import DesignPIR.Defs.WordRAM

/-! Assemble a record from the position-letter assignments of a tabulation region. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM

/-- All assignments to each position agree. -/
def RegionPairsAgree (position letter : ℕ → ℕ) (count : ℕ) : Prop :=
  ∀ i < count, ∀ j < count, position i = position j → letter i = letter j

/-- Input layout for a record assembled from adjacent position-letter pairs. -/
structure RegionRecordBounds (W pairBase recordBase count q width : ℕ)
    (position letter mem : ℕ → ℕ) : Prop where
  countFits : Fits W count
  pairAddressFits : ∀ i < count, Fits W (pairBase + 2 * i + 1)
  recordAddressFits : ∀ p < width, Fits W (recordBase + p)
  positionLt : ∀ i < count, position i < width
  letterLt : ∀ i < count, letter i < q
  pairPosition : ∀ i < count, mem (pairBase + 2 * i) = position i
  pairLetter : ∀ i < count, mem (pairBase + 2 * i + 1) = letter i
  sentinel : ∀ p < width, mem (recordBase + p) = q
  pairsOutside : ∀ i < count,
    (pairBase + 2 * i < recordBase ∨ recordBase + width ≤ pairBase + 2 * i) ∧
    (pairBase + 2 * i + 1 < recordBase ∨ recordBase + width ≤ pairBase + 2 * i + 1)

/-- A record stores the first assignment to each position and whether all assignments agree. -/
structure RegionRecordResult (recordBase count q width : ℕ)
    (position letter before after : ℕ → ℕ) (flag : ℕ) : Prop where
  flagBit : flag = 0 ∨ flag = 1
  consistent : flag = 1 ↔ RegionPairsAgree position letter count
  first : ∀ i < count, (∀ j < i, position j ≠ position i) →
    after (recordBase + position i) = letter i
  unassigned : ∀ p < width, (∀ i < count, position i ≠ p) → after (recordBase + p) = q
  wordsOutside : ∀ a, (a < recordBase ∨ recordBase + width ≤ a) → after a = before a

private def assemblePairBody : Code Basis.standard 11 :=
  .seq (.op (.bin .add 7 5 5)) <|
  .seq (.op (.bin .add 7 0 7)) <|
  .seq (.op (.load 8 7)) <|
  .seq (.op (.bin .add 7 7 6)) <|
  .seq (.op (.load 9 7)) <|
  .seq (.op (.bin .add 8 1 8)) <|
  .seq (.op (.load 10 8)) <|
  .seq (.branch (.eq 10 3) (.op (.store 8 9))
    (.branch (.eq 10 9) (.op (.copy 4 4)) (.op (.const 4 0)))) <|
  .op (.bin .add 5 5 6)

private def assembleRegionRecordCore : Code Basis.standard 11 :=
  .seq (.op (.const 4 1)) <|
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 1)) <|
  .loop (.lt 5 2) assemblePairBody

/-- Load adjacent position-letter pairs into the sentinel-filled record.
Bank slots 0–3 are the pair base, record base, pair count, and sentinel.
Slot 4 returns the consistency bit and slots 5–10 are scratch. -/
def assembleRegionRecordCode {r : ℕ} (bank : Fin 11 → Fin r) : Code Basis.standard r :=
  assembleRegionRecordCore.rename bank

private theorem exists_first_assignment {position : ℕ → ℕ} {i p : ℕ}
    (h : ∃ j, j < i ∧ position j = p) :
    ∃ k, k < i ∧ position k = p ∧ ∀ j < k, position j ≠ p := by
  let k := Nat.find h
  have hk : k < i ∧ position k = p := Nat.find_spec h
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro j hj hpos
  exact Nat.find_min h hj ⟨hj.trans hk.1, hpos⟩

/-- If the assignments agree, the record contains the letter of every input pair. -/
theorem RegionRecordResult.assigned {recordBase count q width flag : ℕ}
    {position letter before after : ℕ → ℕ}
    (h : RegionRecordResult recordBase count q width position letter before after flag)
    (hflag : flag = 1) (i : ℕ) (hi : i < count) :
    after (recordBase + position i) = letter i := by
  obtain ⟨j, hj, hji, hfirst⟩ :=
    exists_first_assignment (show ∃ k, k < count ∧ position k = position i from ⟨i, hi, rfl⟩)
  rw [← hji, h.first j hj (fun k hk h => hfirst k hk (h.trans hji))]
  exact h.consistent.mp hflag j hj i hi hji

/-- When every position is covered, an agreeing set of assignments determines a unique
record, and memory holds its letter at every position. -/
theorem RegionRecordResult.unique_record_of_cover {recordBase count q width flag : ℕ}
    {position letter before after : ℕ → ℕ}
    (h : RegionRecordResult recordBase count q width position letter before after flag)
    (hpos : ∀ i < count, position i < width) (hletter : ∀ i < count, letter i < q)
    (hcover : ∀ p : Fin width, ∃ i, i < count ∧ position i = p.val) :
    flag = 1 ↔ ∃! z : Fin width → Fin q,
      (∀ i (hi : i < count), (z ⟨position i, hpos i hi⟩).val = letter i) := by
  constructor
  · intro hflag
    have hfit (p : Fin width) : after (recordBase + p.val) < q := by
      obtain ⟨i, hi, hp⟩ := hcover p
      rw [← hp, h.assigned hflag i hi]
      exact hletter i hi
    let record : Fin width → Fin q := fun p => ⟨after (recordBase + p.val), hfit p⟩
    refine ⟨record, h.assigned hflag, ?_⟩
    intro other hother
    funext p
    obtain ⟨i, hi, hp⟩ := hcover p
    have hp' : (⟨position i, hpos i hi⟩ : Fin width) = p := Fin.ext hp
    apply Fin.ext
    rw [← hp']
    exact (hother i hi).trans (h.assigned hflag i hi).symm
  · rintro ⟨record, hrecord, _⟩
    apply h.consistent.mpr
    intro i hi j hj hij
    rw [← hrecord i hi, ← hrecord j hj]
    exact congrArg (fun p : Fin width => (record p).val) (Fin.ext hij)

private theorem region_pairs_agree_succ {position letter : ℕ → ℕ} {i : ℕ} :
    RegionPairsAgree position letter (i + 1) ↔
      RegionPairsAgree position letter i ∧
        ∀ j < i, position j = position i → letter j = letter i := by
  constructor
  · intro h
    exact ⟨fun j hj k hk => h j (by omega) k (by omega),
      fun j hj => h j (by omega) i (Nat.lt_succ_self i)⟩
  · rintro ⟨h, hi⟩ j hj k hk he
    by_cases hj' : j < i
    · by_cases hk' : k < i
      · exact h j hj' k hk' he
      · have heq : k = i := by omega
        subst k
        exact hi j hj' he
    · have heq : j = i := by omega
      subst j
      by_cases hk' : k < i
      · exact (hi k hk' he.symm).symm
      · obtain rfl : k = i := by omega
        rfl

private def insertRegionLetter (mem : ℕ → ℕ) (a q letter : ℕ) : ℕ → ℕ :=
  if mem a = q then Function.update mem a letter else mem

private def insertRegionFlag (old q letter flag : ℕ) : ℕ :=
  if old = q ∨ old = letter then flag else 0

private theorem insert_region_letter_ne {mem : ℕ → ℕ} {a q letter p : ℕ} (hne : p ≠ a) :
    insertRegionLetter mem a q letter p = mem p := by
  unfold insertRegionLetter
  split
  · exact Function.update_of_ne hne _ _
  · rfl

private theorem RegionRecordResult.empty {recordBase q width : ℕ} {position letter mem : ℕ → ℕ}
    (hsentinel : ∀ p < width, mem (recordBase + p) = q) :
    RegionRecordResult recordBase 0 q width position letter mem mem 1 where
  flagBit := Or.inr rfl
  consistent := ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim, fun _ => rfl⟩
  first := fun i hi => (Nat.not_lt_zero i hi).elim
  unassigned := fun p hp _ => hsentinel p hp
  wordsOutside := fun _ _ => rfl

private theorem RegionRecordResult.step {recordBase i q width flag : ℕ}
    {position letter before mem : ℕ → ℕ}
    (h : RegionRecordResult recordBase i q width position letter before mem flag)
    (hpos : position i < width) (hletter : ∀ j < i, letter j < q) :
    RegionRecordResult recordBase (i + 1) q width position letter before
      (insertRegionLetter mem (recordBase + position i) q (letter i))
      (insertRegionFlag (mem (recordBase + position i)) q (letter i) flag) := by
  let old := mem (recordBase + position i)
  have hOld : old = q ↔ ∀ j < i, position j ≠ position i := by
    constructor
    · intro hold j hj hpos
      obtain ⟨k, hk, hkpos, hkfirst⟩ := exists_first_assignment ⟨j, hj, hpos⟩
      have hfirst := h.first k hk (fun l hl he => hkfirst l hl (he.trans hkpos))
      rw [hkpos] at hfirst
      have hlt := hletter k hk
      change mem (recordBase + position i) = q at hold
      omega
    · exact h.unassigned (position i) hpos
  have hAgree : RegionPairsAgree position letter (i + 1) ↔
      RegionPairsAgree position letter i ∧ (old = q ∨ old = letter i) := by
    rw [region_pairs_agree_succ]
    constructor
    · rintro ⟨hprev, hnew⟩
      refine ⟨hprev, ?_⟩
      by_cases hold : old = q
      · exact Or.inl hold
      · right
        obtain ⟨k, hk, hkpos, hkfirst⟩ : ∃ k, k < i ∧ position k = position i ∧
            ∀ j < k, position j ≠ position i := exists_first_assignment (by
          by_contra hn
          exact hold (hOld.mpr fun j hj he => hn ⟨j, hj, he⟩))
        calc
          old = letter k := by
            change mem (recordBase + position i) = _
            rw [← hkpos]
            exact h.first k hk (fun j hj he => hkfirst j hj (he.trans hkpos))
          _ = letter i := hnew k hk hkpos
    · rintro ⟨hprev, hold | hold⟩
      · exact ⟨hprev, fun j hj he => (hOld.mp hold j hj he).elim⟩
      · refine ⟨hprev, fun j hj he => ?_⟩
        obtain ⟨k, hk, hkpos, hkfirst⟩ := exists_first_assignment ⟨j, hj, he⟩
        calc
          letter j = letter k := hprev j hj k hk (he.trans hkpos.symm)
          _ = old := by
            change _ = mem (recordBase + position i)
            rw [← hkpos]
            exact (h.first k hk (fun l hl he' => hkfirst l hl (he'.trans hkpos))).symm
          _ = letter i := hold
  constructor
  · change insertRegionFlag old q (letter i) flag = 0 ∨ insertRegionFlag old q (letter i) flag = 1
    by_cases hold : old = q ∨ old = letter i
    · simpa only [insertRegionFlag, ite_eq_left hold] using h.flagBit
    · exact Or.inl (ite_eq_right hold)
  · change insertRegionFlag old q (letter i) flag = 1 ↔ _
    rw [hAgree, ← h.consistent]
    by_cases hold : old = q ∨ old = letter i <;> simp [insertRegionFlag, hold]
  · intro j hj hfirst
    by_cases hj' : j = i
    · subst j
      have hold : old = q := hOld.mpr hfirst
      exact (congrFun (ite_eq_left hold) _).trans (Function.update_self _ _ _)
    · have hjlt : j < i := by omega
      by_cases hold : old = q
      · rw [insert_region_letter_ne (by
          intro he
          exact hOld.mp hold j hjlt (Nat.add_left_cancel he))]
        exact h.first j hjlt hfirst
      · rw [insertRegionLetter, ite_eq_right hold]
        exact h.first j hjlt hfirst
  · intro p hp hn
    rw [insert_region_letter_ne (by
      intro he
      exact hn i (Nat.lt_succ_self i) (Nat.add_left_cancel he).symm)]
    exact h.unassigned p hp (fun j hj => hn j (by omega))
  · intro a ha
    rw [insert_region_letter_ne (by omega : a ≠ recordBase + position i)]
    exact h.wordsOutside a ha

private theorem assemblePairBody_exec {W : ℕ} {x : Data 11}
    (hone : x.regs 6 = 1) (hpair : Fits W (x.regs 0 + (x.regs 5 + x.regs 5) + 1))
    (hrecord : Fits W (x.regs 1 + x.mem (x.regs 0 + (x.regs 5 + x.regs 5))))
    (hnext : Fits W (x.regs 5 + 1)) :
    let pair := x.regs 0 + (x.regs 5 + x.regs 5)
    let addr := x.regs 1 + x.mem pair
    let letter := x.mem (pair + 1)
    ∃ y, ExecWithin W assemblePairBody x y 13 ∧
      y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 ∧
      y.regs 5 = x.regs 5 + 1 ∧ y.regs 6 = 1 ∧
      y.mem = insertRegionLetter x.mem addr (x.regs 3) letter ∧
      y.regs 4 = insertRegionFlag (x.mem addr) (x.regs 3) letter (x.regs 4) := by
  dsimp only
  have hdouble : Fits W (x.regs 5 + x.regs 5) := hpair.of_le (by omega)
  have hstart : Fits W (x.regs 0 + (x.regs 5 + x.regs 5)) := hpair.of_le (by omega)
  apply WP.exists_execWithin
  unfold assemblePairBody
  by_cases hempty : x.mem (x.regs 1 + x.mem (x.regs 0 + (x.regs 5 + x.regs 5))) = x.regs 3
  · wram_exec [hdouble, hstart, hpair, hrecord, hnext, hone, hempty]
    wram_simp
    simp [insertRegionLetter, insertRegionFlag, hempty, hone]
  · by_cases hsame : x.mem (x.regs 1 + x.mem (x.regs 0 + (x.regs 5 + x.regs 5))) =
        x.mem (x.regs 0 + (x.regs 5 + x.regs 5) + 1)
    · wram_exec [hdouble, hstart, hpair, hrecord, hnext, hone, hempty, hsame]
      have hletterNe : x.mem (x.regs 0 + (x.regs 5 + x.regs 5) + 1) ≠ x.regs 3 :=
        fun he => hempty (hsame.trans he)
      wram_simp
      simp [insertRegionLetter, insertRegionFlag, hsame, hletterNe, hone]
    · wram_exec [hdouble, hstart, hpair, hrecord, hnext, hone, hempty, hsame]
      wram_simp
      simp [insertRegionLetter, insertRegionFlag, hempty, hsame, hone]

private structure AssembleInvariant (x : Data 11) (width : ℕ) (position letter : ℕ → ℕ)
    (i : ℕ) (y : Data 11) : Prop where
  pairBase : y.regs 0 = x.regs 0
  recordBase : y.regs 1 = x.regs 1
  count : y.regs 2 = x.regs 2
  sentinel : y.regs 3 = x.regs 3
  one : y.regs 6 = 1
  result : RegionRecordResult (x.regs 1) i (x.regs 3) width position letter x.mem y.mem (y.regs 4)

private theorem assemblePair_loop_step {W width : ℕ} {x y : Data 11} {position letter : ℕ → ℕ}
    (bounds : RegionRecordBounds W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3)
      width position letter x.mem)
    (h : AssembleInvariant x width position letter (y.regs 5) y)
    (hi : y.regs 5 < x.regs 2) :
    ∃ z, ExecWithin W assemblePairBody y z 13 ∧
      AssembleInvariant x width position letter (y.regs 5 + 1) z ∧
      z.regs 5 = y.regs 5 + 1 := by
  let i := y.regs 5
  have hposRead : y.mem (y.regs 0 + (y.regs 5 + y.regs 5)) = position i := by
    rw [h.pairBase, ← Nat.two_mul]
    exact (h.result.wordsOutside _ (bounds.pairsOutside i hi).1).trans (bounds.pairPosition i hi)
  have hletRead : y.mem (y.regs 0 + (y.regs 5 + y.regs 5) + 1) = letter i := by
    rw [h.pairBase, ← Nat.two_mul]
    exact (h.result.wordsOutside _ (bounds.pairsOutside i hi).2).trans (bounds.pairLetter i hi)
  obtain ⟨z, hz, hz0, hz1, hz2, hz3, hz5, hz6, hzmem, hzflag⟩ :=
    assemblePairBody_exec (x := y) h.one
      (by rw [h.pairBase, ← Nat.two_mul]; exact bounds.pairAddressFits i hi)
      (by rw [h.recordBase, hposRead]; exact bounds.recordAddressFits _ (bounds.positionLt i hi))
      (bounds.countFits.of_le hi)
  refine ⟨z, hz, ⟨hz0.trans h.pairBase, hz1.trans h.recordBase, hz2.trans h.count,
    hz3.trans h.sentinel, hz6, ?_⟩, hz5⟩
  rw [h.recordBase, h.sentinel, hposRead, hletRead] at hzmem hzflag
  rw [hzmem, hzflag]
  exact h.result.step (bounds.positionLt i hi) (fun j hj => bounds.letterLt j (hj.trans hi))

private theorem assembleRegionRecordCore_execWithin {W width : ℕ} {x : Data 11}
    {position letter : ℕ → ℕ} (hW : 0 < W)
    (bounds : RegionRecordBounds W (x.regs 0) (x.regs 1) (x.regs 2) (x.regs 3)
      width position letter x.mem) :
    ∃ y, ExecWithin W assembleRegionRecordCore x y (15 * x.regs 2 + 5) ∧
      RegionRecordResult (x.regs 1) (x.regs 2) (x.regs 3) width position letter x.mem y.mem (y.regs 4) ∧
      ∀ i : Fin 4, y.regs (i.castLE (by decide)) = x.regs (i.castLE (by decide)) := by
  let a := ((x.set 4 1).set 5 0).set 6 1
  have ha5 : a.regs 5 = 0 := by wram_simp [a]
  have ha : AssembleInvariant x width position letter (a.regs 5) a := by
    rw [ha5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · wram_simp [a]
    · wram_simp [a]
    · wram_simp [a]
    · wram_simp [a]
    · wram_simp [a]
    · have ha4 : a.regs 4 = 1 := by wram_simp [a]
      rw [ha4]
      exact RegionRecordResult.empty bounds.sentinel
  obtain ⟨y, hy, hI, _⟩ := ExecWithin.loop_count (body := assemblePairBody) (index := 5)
    (limit := 2) (T := 13) (AssembleInvariant x width position letter) (fun _ h => h.count)
    (fun _ h => assemblePair_loop_step bounds h) (x := a) (by rw [ha5]; exact Nat.zero_le _) ha
  have hflag : Exec (B := Basis.standard) W (.op (.const 4 1)) x (x.set 4 1) 1 :=
    Exec.const (fits_one hW.ne')
  have hidx : Exec (B := Basis.standard) W (.op (.const 5 0)) (x.set 4 1)
      ((x.set 4 1).set 5 0) 1 := Exec.const (fits_zero W)
  have hone : Exec (B := Basis.standard) W (.op (.const 6 1)) ((x.set 4 1).set 5 0) a 1 :=
    Exec.const (fits_one hW.ne')
  refine ⟨y, (hflag.within.seq (hidx.within.seq (hone.within.seq hy))).mono
    (by rw [ha5]; omega), hI.result, ?_⟩
  intro j
  fin_cases j
  · exact hI.pairBase
  · exact hI.recordBase
  · exact hI.count
  · exact hI.sentinel

/-- The inverse record assembler checks all overlaps in linear time and frames every
word outside the record. -/
theorem assembleRegionRecordCode_execWithin {W r width : ℕ} {x : Data r} {position letter : ℕ → ℕ}
    (bank : Fin 11 → Fin r) (hbank : Function.Injective bank) (hW : 0 < W)
    (bounds : RegionRecordBounds W (x.regs (bank 0)) (x.regs (bank 1)) (x.regs (bank 2))
      (x.regs (bank 3)) width position letter x.mem) :
    ∃ y, ExecWithin W (assembleRegionRecordCode bank) x y (15 * x.regs (bank 2) + 5) ∧
      RegionRecordResult (x.regs (bank 1)) (x.regs (bank 2)) (x.regs (bank 3))
        width position letter x.mem y.mem (y.regs (bank 4)) ∧
      (∀ i : Fin 4, y.regs (bank (i.castLE (by decide))) = x.regs (bank (i.castLE (by decide)))) ∧
      ∀ i, (∀ j, bank j ≠ i) → y.regs i = x.regs i := by
  obtain ⟨y, he, ⟨hresult, hregs⟩, hframe⟩ :=
    ExecWithin.rename_post hbank (assembleRegionRecordCore_execWithin (x := x.comap bank) hW bounds)
  exact ⟨y, he, hresult, hregs, hframe⟩

end DesignPIR.Lib.TreeServers
