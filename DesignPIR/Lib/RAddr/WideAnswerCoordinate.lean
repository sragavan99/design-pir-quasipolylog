import DesignPIR.Lib.TwoServers.AnswerCoordinate
import DesignPIR.Lib.TwoClient.TableLengths
import DesignPIR.Lib.RamKit.Encoding
import DesignPIR.Lib.RAddr.WideMasks
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-! # Rank a capped answer coordinate with a two-word position mask -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Finset

private def below {w : ℕ} (S : Finset (Fin w)) (i : ℕ) : Finset (Fin w) :=
  S.filter fun p => p.val < i

private def colexRank {w : ℕ} (S : Finset (Fin w)) : ℕ :=
  ∑ p ∈ S, p.val.choose ((below S p.val).card + 1)

private theorem card_eq_below_add_above {w : ℕ} (S : Finset (Fin w)) (p : Fin w) :
    S.card = (below S p.val).card + (S.filter (p < ·)).card + if p ∈ S then 1 else 0 := by
  have hunion : below S p.val ∪ S.filter (p < ·) = S.erase p := by
    ext q
    simp only [below, mem_union, mem_filter, mem_erase, ← Fin.lt_def]
    constructor
    · rintro (⟨hq, hlt⟩ | ⟨hq, hlt⟩)
      · exact ⟨hlt.ne, hq⟩
      · exact ⟨hlt.ne', hq⟩
    · intro ⟨hne, hq⟩
      exact hne.lt_or_gt.elim (fun h => Or.inl ⟨hq, h⟩) (fun h => Or.inr ⟨hq, h⟩)
  have hd : Disjoint (below S p.val) (S.filter (p < ·)) := by
    rw [disjoint_left]
    intro q hq hq'
    exact (mem_filter.mp hq').2.not_gt (mem_filter.mp hq).2
  rw [← card_union_of_disjoint hd, hunion]
  split_ifs with hp
  · exact (card_erase_add_one hp).symm
  · simp [erase_eq_of_notMem hp]

private theorem same_size_rank_eq {w : ℕ} (S : Finset (Fin w)) :
    TwoBuild.sameSizeColexRank S = colexRank S := by
  rw [TwoBuild.sameSizeColexRank_eq_sum]
  apply sum_congr rfl
  intro p hp
  congr 1
  have hc := card_eq_below_add_above S p
  rw [ite_eq_left hp] at hc
  omega

private def sizePrefix (w t : ℕ) : ℕ :=
  ∑ i ∈ range t, w.choose i * 2 ^ i

private theorem table_coord_eq_rank {w k : ℕ}
    (c : TableCoordinate F2 (cappedDictionary (X := Fin w) k)) :
    (TwoBuild.tableCoord (cappedDictionary (X := Fin w) k) TwoBuild.binaryLetter c).val =
      sizePrefix w c.1.val.card + 2 ^ c.1.val.card * colexRank c.1.val +
        (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).val := by
  have h := TwoBuild.tableCoord_capped_val (Alphabet := F2) TwoBuild.binaryLetter c
  rw [same_size_rank_eq, Nat.mul_comm (colexRank _)] at h
  exact h

private theorem weighted_choose_le (w k i : ℕ) (hi : i ≤ k) :
    w.choose i * 2 ^ i ≤ TwoClient.tableLength w k :=
  single_le_sum (f := fun i => w.choose i * 2 ^ i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem one_le_table_length (w k : ℕ) : 1 ≤ TwoClient.tableLength w k := by
  simpa using weighted_choose_le w k 0 (Nat.zero_le k)

private theorem fits_from_table_bound {W w k : ℕ}
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k)) :
    Fits W (TwoClient.tableLength w k) ∧ Fits W (2 * (w + 1)) :=
  ⟨hfit.of_le (Nat.le_mul_of_pos_left _ (by omega)),
    hfit.of_le (Nat.le_mul_of_pos_right _ (one_le_table_length w k))⟩

private def binomialBody : Code Basis.standard 24 :=
  .seq (.op (.bin .sub 15 5 13)) <|
  .seq (.op (.bin .mul 15 14 15)) <|
  .seq (.op (.bin .add 13 13 11)) <|
  .op (.bin .div 14 15 13)

private def binomialSetup : Code Basis.standard 24 :=
  .seq (.op (.const 13 0)) (.op (.const 14 1))

private def binomialCode : Code Basis.standard 24 :=
  .seq binomialSetup (.loop (.lt 13 6) binomialBody)

private structure BinomialState (n t : ℕ) (mem : ℕ → ℕ) (i : ℕ) (x : Data 24) : Prop where
  upper : x.regs 5 = n
  target : x.regs 6 = t
  one : x.regs 11 = 1
  value : x.regs 14 = n.choose i
  memory : x.mem = mem

private theorem binomial_body_exec {W w k n t : ℕ} {x : Data 24} {mem : ℕ → ℕ}
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k))
    (hn : n ≤ w) (ht : t ≤ k) (htfit : Fits W t)
    (hx : BinomialState n t mem (x.regs 13) x) (hi : x.regs 13 < t) :
    ∃ y, ExecWithin W binomialBody x y 4 ∧
      BinomialState n t mem (x.regs 13 + 1) y ∧ y.regs 13 = x.regs 13 + 1 := by
  let i := x.regs 13
  have hfit' := fits_from_table_bound hfit
  have hchoose (a : ℕ) (ha : a ≤ k) : n.choose a ≤ TwoClient.tableLength w k := by
    apply (Nat.choose_le_choose a hn).trans
    exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans (weighted_choose_le w k a ha)
  have hsub : Fits W (n - i) :=
    hfit'.2.of_le (by omega)
  have hmul : Fits W (n.choose i * (n - i)) := hfit.of_le (by
    rw [Nat.mul_comm (n.choose i)]
    exact Nat.mul_le_mul (by omega) (hchoose i (hi.le.trans ht)))
  have hinc : Fits W (i + 1) := htfit.of_le hi
  have hout : Fits W (n.choose (i + 1)) := hfit'.1.of_le (hchoose _ (hi.trans_le ht))
  have hdiv : n.choose i * (n - i) / (i + 1) = n.choose (i + 1) := by
    apply Nat.div_eq_of_eq_mul_right (by omega : 0 < i + 1)
    rw [Nat.mul_comm (i + 1), Nat.choose_succ_right_eq]
  let y := (((x.set 15 (n - i)).set 15 (n.choose i * (n - i))).set 13 (i + 1)).set 14
    (n.choose (i + 1))
  refine ⟨y, ?_, ⟨hx.upper, hx.target, hx.one, rfl, hx.memory⟩, rfl⟩
  have hv : x.regs 14 = n.choose i := hx.value
  have hi' : x.regs 13 = i := rfl
  unfold binomialBody
  wram_exec [hx.upper, hx.one, hv, hi', hsub, hmul, hinc, hdiv, hout]

private theorem binomial_code_exec {W w k n t : ℕ} (x : Data 24)
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k))
    (hn : n ≤ w) (ht : t ≤ k) (htfit : Fits W t)
    (h5 : x.regs 5 = n) (h6 : x.regs 6 = t) (h11 : x.regs 11 = 1) :
    ∃ y, ExecWithin W binomialCode x y (6 * t + 4) ∧ y.regs 14 = n.choose t ∧
      y.mem = x.mem := by
  have htwo : Fits W 2 := (fits_from_table_bound hfit).2.of_le (by omega)
  have hzero : Fits W 0 := htwo.of_le (by decide)
  have hone : Fits W 1 := htwo.of_le (by decide)
  let z := (x.set 13 0).set 14 1
  have hz : ExecWithin W binomialSetup x z 2 := by
    unfold binomialSetup
    wram_exec [hzero, hone]
  have hs : BinomialState n t x.mem (z.regs 13) z :=
    ⟨h5, h6, h11, (Nat.choose_zero_right n).symm, rfl⟩
  obtain ⟨y, hy, he, _⟩ := ExecWithin.loop_count (index := 13) (limit := 6) (body := binomialBody)
    (T := 4) (N := t) (BinomialState n t x.mem) (fun _ h => h.target)
    (fun _ h hi => binomial_body_exec hfit hn ht htfit h hi) (x := z)
    (Nat.zero_le t) hs
  have he' : ExecWithin W binomialCode x y (6 * t + 4) :=
    (hz.seq hy).mono (by change 2 + ((t - 0) * (4 + 2) + 2) ≤ _; omega)
  exact ⟨y, he', he.value, he.memory⟩

private theorem below_succ {w : ℕ} (S : Finset (Fin w)) (p : Fin w) :
    below S (p.val + 1) = if p ∈ S then insert p (below S p.val) else below S p.val := by
  ext q
  by_cases hq : q = p
  · subst q
    by_cases hp : p ∈ S <;> simp [below, hp]
  · have hv : q.val ≠ p.val := fun h => hq (Fin.ext h)
    have he : q.val < p.val + 1 ↔ q.val < p.val := by omega
    by_cases hp : p ∈ S
    · simp only [below, ite_eq_left hp, mem_filter, mem_insert, hq, false_or, he]
    · simp only [below, ite_eq_right hp, mem_filter, he]

private theorem not_mem_below {w : ℕ} (S : Finset (Fin w)) (p : Fin w) :
    p ∉ below S p.val := by simp [below]

private theorem below_subset {w : ℕ} (S : Finset (Fin w)) (i : ℕ) :
    below S i ⊆ S := filter_subset _ _

private def rankPrefix {w : ℕ} (S : Finset (Fin w)) (i : ℕ) : ℕ :=
  ∑ p ∈ below S i, p.val.choose ((below S p.val).card + 1)

private theorem rank_prefix_le {w : ℕ} (S : Finset (Fin w)) (i : ℕ) :
    rankPrefix S i ≤ colexRank S :=
  sum_le_sum_of_subset_of_nonneg (below_subset S i) (fun _ _ _ => Nat.zero_le _)

private theorem below_width {w : ℕ} (S : Finset (Fin w)) : below S w = S :=
  filter_true_of_mem fun p _ => p.isLt

private def coordinateScanSetup : Code Basis.standard 24 :=
  .seq (.op (.const 5 0)) <|
  .seq (.op (.const 6 0)) <|
  .seq (.op (.const 7 0)) <|
  .seq (.op (.const 8 1)) <|
  .seq (.op (.width 21)) <|
  .seq (.op (.const 11 1)) <|
  .op (.const 12 2)

private def coordinateScanHit : Code Basis.standard 24 :=
  .seq (.op (.bin .add 6 6 11)) <|
  .seq binomialCode <|
  .seq (.op (.bin .add 7 7 14)) <|
  .op (.bin .mul 8 8 12)

private def coordinateScanSelect : Code Basis.standard 24 :=
  .branch (.eq 10 11) coordinateScanHit (.op (.copy 6 6))

private def coordinateReadBank : Fin 7 → Fin 24 := ![10, 2, 20, 5, 21, 9, 22]

private def coordinateScanBody : Code Basis.standard 24 :=
  .seq (readTwoWordBitCode.rename coordinateReadBank) <|
  .seq coordinateScanSelect <|
  .op (.bin .add 5 5 11)

private structure CoordinateScanState {w : ℕ} (S : Finset (Fin w)) (W lo hi : ℕ)
    (mem : ℕ → ℕ) (i : ℕ) (x : Data 24) : Prop where
  width : x.regs 0 = w
  count : x.regs 6 = (below S i).card
  rank : x.regs 7 = rankPrefix S i
  scale : x.regs 8 = 2 ^ (below S i).card
  low : x.regs 2 = lo
  high : x.regs 20 = hi
  physicalWidth : x.regs 21 = W
  one : x.regs 11 = 1
  two : x.regs 12 = 2
  memory : x.mem = mem

private theorem coordinate_scan_hit_exec {W w k i : ℕ} {mem : ℕ → ℕ} {x : Data 24}
    {S : Finset (Fin w)} {hi : i < w}
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k)) (hk : Fits W k)
    (hsize : S.card ≤ k) (hrank : colexRank S ≤ TwoClient.tableLength w k)
    (hscale : 2 ^ S.card ≤ TwoClient.tableLength w k)
    (hp : (⟨i, hi⟩ : Fin w) ∈ S) (hxi : x.regs 5 = i)
    (hc : x.regs 6 = (below S i).card) (hr : x.regs 7 = rankPrefix S i)
    (hs : x.regs 8 = 2 ^ (below S i).card) (h₁ : x.regs 11 = 1) (h₂ : x.regs 12 = 2)
    (hm : x.mem = mem) :
    ∃ y, ExecWithin W coordinateScanHit x y (6 * k + 7) ∧
      y.regs 6 = (below S (i + 1)).card ∧ y.regs 7 = rankPrefix S (i + 1) ∧
      y.regs 8 = 2 ^ (below S (i + 1)).card ∧ y.mem = mem := by
  let p : Fin w := ⟨i, hi⟩
  let t := (below S i).card + 1
  have hprefix : below S (i + 1) = insert p (below S i) := by
    simpa only [p, ite_eq_left hp] using below_succ S p
  have hcard : (below S (i + 1)).card = t := by
    rw [hprefix, card_insert_of_notMem (not_mem_below S p)]
  have hRankSum : rankPrefix S (i + 1) = rankPrefix S i + i.choose t := by
    unfold rankPrefix
    rw [hprefix, sum_insert (not_mem_below S p), Nat.add_comm]
  have htk : t ≤ k := hcard ▸ (card_le_card (below_subset S (i + 1))).trans hsize
  have htf : Fits W t := hk.of_le htk
  let a := x.set 6 t
  have ha : ExecWithin W (.op (.bin .add 6 6 11)) x a 1 := by
    wram_exec [hc, h₁, htf]
  obtain ⟨b, hb, hb14, hbm⟩ := binomial_code_exec a hfit hi.le htk htf hxi rfl h₁
  have hb7 : b.regs 7 = rankPrefix S i := (hb.regs_eq (by decide)).trans hr
  have hb8 : b.regs 8 = 2 ^ (below S i).card := (hb.regs_eq (by decide)).trans hs
  have hb12 : b.regs 12 = 2 := (hb.regs_eq (by decide)).trans h₂
  have hf := (fits_from_table_bound hfit).1
  have hrf : Fits W (rankPrefix S (i + 1)) :=
    hf.of_le ((rank_prefix_le S _).trans hrank)
  have hsf : Fits W (2 ^ (below S (i + 1)).card) :=
    hf.of_le ((Nat.pow_le_pow_right two_pos (card_le_card (below_subset S _))).trans hscale)
  have hpow : 2 ^ (below S i).card * 2 = 2 ^ (below S (i + 1)).card := by rw [hcard, pow_succ]
  let y := (b.set 7 (rankPrefix S (i + 1))).set 8 (2 ^ (below S (i + 1)).card)
  have hy : ExecWithin W
      (.seq (.op (.bin .add 7 7 14)) (.op (.bin .mul 8 8 12))) b y 2 := by
    wram_exec [hb7, hb8, hb12, hb14, hRankSum.symm, hpow, hrf, hsf]
  refine ⟨y, ?_, (hb.regs_eq (by decide)).trans hcard.symm, rfl, rfl, hbm.trans hm⟩
  exact (ha.seq (hb.seq hy)).mono (by omega)

private theorem coordinate_scan_select_exec {W w k i mask : ℕ} {mem : ℕ → ℕ}
    {x : Data 24} {S : Finset (Fin w)}
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k)) (hk : Fits W k)
    (hsize : S.card ≤ k) (hrank : colexRank S ≤ TwoClient.tableLength w k)
    (hscale : 2 ^ S.card ≤ TwoClient.tableLength w k)
    (hbits : ∀ p : Fin w, RamKit.wordBit mask p.val = if p ∈ S then 1 else 0)
    (hi : i < w) (hidx : x.regs 5 = i) (hbit : x.regs 10 = RamKit.wordBit mask i)
    (hc : x.regs 6 = (below S i).card) (hr : x.regs 7 = rankPrefix S i)
    (hs : x.regs 8 = 2 ^ (below S i).card) (hone : x.regs 11 = 1)
    (htwo : x.regs 12 = 2) (hm : x.mem = mem) :
    ∃ y, ExecWithin W coordinateScanSelect x y (6 * k + 8) ∧
      y.regs 6 = (below S (i + 1)).card ∧ y.regs 7 = rankPrefix S (i + 1) ∧
      y.regs 8 = 2 ^ (below S (i + 1)).card ∧ y.mem = mem := by
  let p : Fin w := ⟨i, hi⟩
  have heq : (Cond.eq 10 11).Holds x ↔ p ∈ S := by
    rw [Cond.holds_eq, hone, hbit, show RamKit.wordBit mask i = _ from hbits p]
    by_cases hp : p ∈ S <;> simp [hp]
  by_cases hp : p ∈ S
  · obtain ⟨y, hy, hs⟩ := coordinate_scan_hit_exec (x := x) hfit hk hsize hrank hscale hp
      hidx hc hr hs hone htwo hm
    exact ⟨y, (ExecWithin.branch_pos (heq.mpr hp) hy).mono (by omega), hs⟩
  · let y := x.set 6 (x.regs 6)
    have hy : ExecWithin (B := Basis.standard) W (.op (.copy 6 6)) x y 1 :=
      ExecWithin.copy
    have hprefix : below S (i + 1) = below S i := by
      simpa only [p, ite_eq_right hp] using below_succ S p
    refine ⟨y, (ExecWithin.branch_neg (fun h => hp (heq.mp h)) hy).mono (by omega),
      hprefix.symm ▸ hc, ?_, hprefix.symm ▸ hs, hm⟩
    change x.regs 7 = rankPrefix S (i + 1)
    simpa only [rankPrefix, hprefix] using hr

private theorem coordinate_scan_body_exec {W w k lo hi : ℕ} {mem : ℕ → ℕ} {x : Data 24}
    {S : Finset (Fin w)} (hW : 0 < W)
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k)) (hk : Fits W k)
    (hlo : Fits W lo) (hhi : Fits W hi) (hsize : S.card ≤ k)
    (hrank : colexRank S ≤ TwoClient.tableLength w k)
    (hscale : 2 ^ S.card ≤ TwoClient.tableLength w k)
    (hbits : ∀ p : Fin w, RamKit.wordBit (twoWordValue W lo hi) p.val =
      if p ∈ S then 1 else 0)
    (hi' : x.regs 5 < w) (hx : CoordinateScanState S W lo hi mem (x.regs 5) x) :
    ∃ y, ExecWithin W coordinateScanBody x y (6 * k + 15) ∧
      CoordinateScanState S W lo hi mem (x.regs 5 + 1) y ∧ y.regs 5 = x.regs 5 + 1 := by
  let i := x.regs 5
  have htwo := (fits_from_table_bound hfit).2
  have hiFit : Fits W (i + 1) := htwo.of_le (by omega)
  obtain ⟨a, ha, ⟨haBit, _, haMem⟩, _⟩ := ExecWithin.rename_post
    (by decide : Function.Injective coordinateReadBank)
    (read_two_word_bit_code_exec (x.comap coordinateReadBank) hW
      (show x.regs 21 = W from hx.physicalWidth)
      (show Fits W (x.regs 2) by rwa [hx.low])
      (show Fits W (x.regs 20) by rwa [hx.high])
      (show Fits W (x.regs 5) from hiFit.of_le (Nat.le_succ i)))
  have haBit' : a.regs 10 = RamKit.wordBit (twoWordValue W lo hi) i := by
    change a.regs 10 = RamKit.wordBit (twoWordValue W (x.regs 2) (x.regs 20)) (x.regs 5) at haBit
    rwa [hx.low, hx.high] at haBit
  obtain ⟨b, hb, hbc, hbr, hbs, hbm⟩ := coordinate_scan_select_exec
    hfit hk hsize hrank hscale hbits hi' (ha.regs_eq (by decide)) haBit'
    ((ha.regs_eq (by decide)).trans hx.count)
    ((ha.regs_eq (by decide)).trans hx.rank)
    ((ha.regs_eq (by decide)).trans hx.scale)
    ((ha.regs_eq (by decide)).trans hx.one)
    ((ha.regs_eq (by decide)).trans hx.two) (haMem.trans hx.memory)
  have hreadSelect := ha.seq hb
  have hb5 : b.regs 5 = i := hreadSelect.regs_eq (by decide)
  have hb11 : b.regs 11 = 1 := (hreadSelect.regs_eq (by decide)).trans hx.one
  let y := b.set 5 (i + 1)
  have hy : ExecWithin W (.op (.bin .add 5 5 11)) b y 1 := by
    wram_exec [hb5, hb11, hiFit]
  have he : ExecWithin W coordinateScanBody x y (6 * k + 15) :=
    (ha.seq (hb.seq hy)).mono (by omega)
  refine ⟨y, he, ⟨?_, hbc, hbr, hbs, ?_, ?_, ?_, ?_, ?_, hbm⟩, rfl⟩
  · exact (he.regs_eq (by decide)).trans hx.width
  · exact (he.regs_eq (by decide)).trans hx.low
  · exact (he.regs_eq (by decide)).trans hx.high
  · exact (he.regs_eq (by decide)).trans hx.physicalWidth
  · exact (he.regs_eq (by decide)).trans hx.one
  · exact (he.regs_eq (by decide)).trans hx.two

private def tableLengthBank (i : Fin 8) : Fin 24 :=
  ⟨16 + i.val, by have := i.isLt; omega⟩

private theorem table_length_bank_injective : Function.Injective tableLengthBank := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 16 + i.val = 16 + j.val at he
  omega

private def sizePrefixArgs : Code Basis.standard 24 :=
  .seq (.op (.copy 16 0)) (.op (.bin .sub 17 6 11))

private def sizePrefixCode : Code Basis.standard 24 :=
  .branch (.lt 6 11) (.op (.const 18 0))
    (.seq sizePrefixArgs (TwoClient.tableLengthCode.rename tableLengthBank))

private theorem size_prefix_code_exec {W w k t : ℕ} (x : Data 24)
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k)) (hk : Fits W k)
    (ht : t ≤ k) (hwidth : x.regs 0 = w) (hcount : x.regs 6 = t) (hone : x.regs 11 = 1) :
    ∃ y, ExecWithin W sizePrefixCode x y (9 * k + 11) ∧
      y.regs 18 = sizePrefix w t ∧ y.mem = x.mem := by
  by_cases ht0 : t = 0
  · have h0 : Fits W 0 := Nat.two_pow_pos W
    have hz : ExecWithin (B := Basis.standard) W (.op (.const 18 0)) x (x.set 18 0) 1 := ExecWithin.const h0
    have htest : (Cond.lt 6 11).Holds x := by
      rw [Cond.holds_lt, hcount, hone, ht0]
      decide
    refine ⟨x.set 18 0, (ExecWithin.branch_pos htest hz).mono (by omega), ?_, rfl⟩
    simp [sizePrefix, ht0]
  · have htest : ¬(Cond.lt 6 11).Holds x := by
      rw [Cond.holds_lt, hcount, hone]
      omega
    have htk : t - 1 ≤ k := (Nat.sub_le _ _).trans ht
    have hcap : Fits W (t - 1) := hk.of_le htk
    let a := (x.set 16 w).set 17 (t - 1)
    have ha : ExecWithin W sizePrefixArgs x a 2 := by
      unfold sizePrefixArgs
      wram_exec [hwidth, hcount, hone, hcap]
    have hfit' : Fits W (2 * (w + 1) * TwoClient.tableLength w (t - 1)) :=
      hfit.of_le (Nat.mul_le_mul_left _ (TwoClient.table_length_mono w htk))
    have hc := TwoClient.table_length_code_exec (a.comap tableLengthBank)
      (width := w) (cap := t - 1) rfl rfl hcap hfit'
    obtain ⟨y, hy, hmem, _, _, hvalue⟩ := hc
    have hcall : ∃ y, ExecWithin W TwoClient.tableLengthCode (a.comap tableLengthBank) y
          (9 * (t - 1) + 8) ∧
        y.mem = a.mem ∧ y.regs 2 = TwoClient.tableLength w (t - 1) := ⟨y, hy, hmem, hvalue⟩
    obtain ⟨b, hb, ⟨hbm, hbv⟩, _⟩ := ExecWithin.rename_post table_length_bank_injective hcall
    refine ⟨b, (ExecWithin.branch_neg htest (ha.seq hb)).mono (by omega), ?_, hbm⟩
    change b.regs 18 = _ at hbv
    rw [hbv, TwoClient.tableLength, sizePrefix, show t - 1 + 1 = t by omega]

private def coordinateFinish : Code Basis.standard 24 :=
  .seq (.op (.bin .mul 4 8 7)) <|
  .seq (.op (.bin .add 4 18 4)) <|
  .op (.bin .add 4 4 3)

/-- Read the logical width in r0, the cap in r1, the answer mask in r2 and r20
(low word first), and the compact binary word in r3. Return the table index in r4. -/
def wideAnswerCoordinateCode : Code Basis.standard 24 :=
  .seq coordinateScanSetup <|
  .seq (.loop (.lt 5 0) coordinateScanBody) <|
  .seq sizePrefixCode coordinateFinish

def wideAnswerCoordinateSteps (w k : ℕ) : ℕ :=
  w * (6 * k + 18) + 9 * k + 24

theorem wideAnswerCoordinateCode_isRegOnly : IsRegOnlyCode wideAnswerCoordinateCode := by decide

/-- The wide scan ranks the same capped-table bit as the one-word coordinate routine. -/
theorem wide_answer_coordinate_code_exec {W w k : ℕ} (x : Data 24)
    (c : TableCoordinate F2 (cappedDictionary (X := Fin w) k))
    (hw : x.regs 0 = w) (hk : x.regs 1 = k)
    (hword : x.regs 3 = (TwoBuild.wordCode TwoBuild.binaryLetter c.1.val c.2).val)
    (hbits : ∀ p : Fin w, RamKit.wordBit (twoWordValue W (x.regs 2) (x.regs 20)) p.val =
      if p ∈ c.1.val then 1 else 0)
    (hkFit : Fits W k) (hlo : Fits W (x.regs 2)) (hhi : Fits W (x.regs 20))
    (hfit : Fits W (2 * (w + 1) * TwoClient.tableLength w k))
    (hW : 0 < W) :
    ∃ y, ExecWithin W wideAnswerCoordinateCode x y (wideAnswerCoordinateSteps w k) ∧
      y.regs 4 = (TwoBuild.tableCoord (cappedDictionary (X := Fin w) k)
        TwoBuild.binaryLetter c).val ∧ y.mem = x.mem ∧
      y.regs 0 = w ∧ y.regs 1 = k ∧ y.regs 2 = x.regs 2 ∧ y.regs 3 = x.regs 3 := by
  let S := c.1.val
  let t := S.card
  let rank := colexRank S
  let offset := sizePrefix w t
  let index := offset + 2 ^ t * rank + x.regs 3
  have hindex : index = (TwoBuild.tableCoord _ TwoBuild.binaryLetter c).val := by
    rw [table_coord_eq_rank]
    exact congrArg (offset + 2 ^ t * rank + ·) hword
  have hindexlt : index < TwoClient.tableLength w k := by
    rw [hindex, ← TwoClient.card_table_coordinate]
    exact Fin.isLt _
  have hf := fits_from_table_bound hfit
  have htcap : t ≤ k := (mem_filter.mp c.1.property).2
  have htw : t ≤ w := by simpa using card_le_univ S
  have hscale : 2 ^ t ≤ TwoClient.tableLength w k :=
    (Nat.le_mul_of_pos_left _ (Nat.choose_pos htw)).trans (weighted_choose_le w k t htcap)
  have hrank : rank ≤ TwoClient.tableLength w k := by
    have hr : rank ≤ 2 ^ t * rank := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    exact hr.trans (Nat.le_of_lt ((show 2 ^ t * rank ≤ index by dsimp [index]; omega).trans_lt hindexlt))
  have htwo : Fits W 2 := hf.2.of_le (by omega)
  have hzero : Fits W 0 := htwo.of_le (by decide)
  have hone : Fits W 1 := htwo.of_le (by decide)
  let z := ((((((x.set 5 0).set 6 0).set 7 0).set 8 1).set 21 W).set 11 1).set 12 2
  have hz : ExecWithin W coordinateScanSetup x z 7 := by
    unfold coordinateScanSetup
    wram_exec [hzero, hone, htwo, fits_self W]
  have hbelow : below S 0 = ∅ := by simp [below]
  have hs : CoordinateScanState S W (x.regs 2) (x.regs 20) x.mem (z.regs 5) z := by
    change CoordinateScanState S W (x.regs 2) (x.regs 20) x.mem 0 z
    refine ⟨hw, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · change 0 = (below S 0).card
      rw [hbelow, card_empty]
    · change 0 = rankPrefix S 0
      simp [rankPrefix, hbelow]
    · change 1 = 2 ^ (below S 0).card
      rw [hbelow, card_empty, pow_zero]
  obtain ⟨a, ha, hsa, _⟩ := ExecWithin.loop_count (index := 5) (limit := 0)
    (body := coordinateScanBody) (N := w) (T := 6 * k + 15)
    (CoordinateScanState S W (x.regs 2) (x.regs 20) x.mem) (fun _ h => h.width)
    (fun _ h hi => coordinate_scan_body_exec hW hfit hkFit hlo hhi htcap hrank hscale hbits hi h)
    (x := z) (Nat.zero_le w) hs
  have hat : a.regs 6 = t := by simpa only [below_width] using hsa.count
  obtain ⟨b, hb, hb18, hbm⟩ := size_prefix_code_exec a hfit hkFit htcap hsa.width hat hsa.one
  have hb8 : b.regs 8 = 2 ^ t := by
    rw [hb.regs_eq (by decide), hsa.scale, below_width]
  have hb7 : b.regs 7 = rank := by
    rw [hb.regs_eq (by decide), hsa.rank, rankPrefix, below_width]
    rfl
  have hb3 : b.regs 3 = x.regs 3 :=
    (hb.regs_eq (by decide)).trans (ha.regs_eq (by decide))
  have hprod : Fits W (2 ^ t * rank) :=
    hf.1.of_le ((show 2 ^ t * rank ≤ index by dsimp [index]; omega).trans hindexlt.le)
  have hsum : Fits W (offset + 2 ^ t * rank) :=
    hf.1.of_le ((Nat.le_add_right _ _).trans hindexlt.le)
  have hij : Fits W index := hf.1.of_le hindexlt.le
  let y := ((b.set 4 (2 ^ t * rank)).set 4 (offset + 2 ^ t * rank)).set 4 index
  have hy : ExecWithin W coordinateFinish b y 3 := by
    unfold coordinateFinish
    wram_exec [hb8, hb7, hb18, hb3, hprod, hsum, hij]
  have he : ExecWithin W wideAnswerCoordinateCode x y (wideAnswerCoordinateSteps w k) :=
    (hz.seq (ha.seq (hb.seq hy))).mono (by
      unfold wideAnswerCoordinateSteps
      change 7 + (((w - 0) * (6 * k + 15 + 2) + 2) + (9 * k + 11 + 3)) ≤ _
      rw [Nat.sub_zero, show 6 * k + 15 + 2 = 6 * k + 17 by omega]
      have hm := Nat.mul_le_mul_left w (show 6 * k + 17 ≤ 6 * k + 18 by omega)
      omega)
  exact ⟨y, he, hindex, hbm.trans hsa.memory, (he.regs_eq (by decide)).trans hw,
    (he.regs_eq (by decide)).trans hk, he.regs_eq (by decide), he.regs_eq (by decide)⟩

/-- The cost depends exponentially on the stage and is independent of the physical word width. -/
theorem wideAnswerCoordinateSteps_le_stage_pow (J : ℕ) :
    wideAnswerCoordinateSteps (lagrangeWidth J) J ≤ 2 ^ (2 * J + 7) := by
  let p := 2 ^ J
  have hp : 1 ≤ p := Nat.one_le_two_pow
  have hJp : J ≤ p := Nat.lt_two_pow_self.le
  have hw : lagrangeWidth J ≤ 2 * p := by
    unfold lagrangeWidth
    rw [pow_succ]
    dsimp [p]
    omega
  have hscan := Nat.mul_le_mul hw (show 6 * J + 18 ≤ 24 * p by omega)
  have htail := Nat.mul_le_mul_left p hp
  rw [pow_add, two_mul, pow_add]
  change wideAnswerCoordinateSteps (lagrangeWidth J) J ≤ p * p * 128
  unfold wideAnswerCoordinateSteps
  nlinarith

end DesignPIR.Lib.RAddr
