import DesignPIR.Lib.Tables.TabulateCode
import DesignPIR.Lib.Tables.Packed
import CslibFrontier.Computability.WordRAM.CountingLoop

/-! # Executions of the tabulation loops -/

namespace DesignPIR.Lib.Tables
set_option autoImplicit false

open Cslib.WordRAM Cslib.WordRAM.Data TabulateReg Finset

/-- Words strictly before or at/after the two endpoints of an address range. -/
def OutsideWords (base length a : ℕ) : Prop := a < base ∨ base + length ≤ a

/-- A word array agrees outside the written region with the input state. -/
def FrameWords {r : ℕ} (x y : Data r) (base length : ℕ) : Prop :=
  ∀ a, OutsideWords base length a → y.mem a = x.mem a

/-- Two half-open word ranges can be placed without overlap. -/
def DisjointWords (a lenA b lenB : ℕ) : Prop := a + lenA ≤ b ∨ b + lenB ≤ a

theorem outside_words_of_disjoint {a la b lb j : ℕ} (h : DisjointWords a la b lb) (hj : j < lb) :
    OutsideWords a la (b + j) := by
  unfold DisjointWords OutsideWords at *
  omega

theorem frame_words_trans {r a len : ℕ} {x y z : Data r}
    (hxy : FrameWords x y a len) (hyz : FrameWords y z a len) : FrameWords x z a len :=
  fun b h => (hyz b h).trans (hxy b h)

theorem frame_words_of_write {r base len off val : ℕ} {x : Data r} (h : off < len) :
    FrameWords x (x.write (base + off) val) base len := by
  intro a ha
  exact Data.write_mem_of_ne (x := x) (v := val) (a := base + off) (b := a) (by unfold OutsideWords at ha; omega)

theorem frame_words_of_subrange {r a len b subLen : ℕ} {x y : Data r}
    (h : FrameWords x y b subLen) (hle : a ≤ b) (hend : b + subLen ≤ a + len) :
    FrameWords x y a len := by
  intro c hc
  apply h
  unfold OutsideWords at *
  omega

theorem packed_table_at_frame {r W a len b n : ℕ} {x y : Data r} {bits : Bits n}
    (h : FrameWords x y a len) (hab : DisjointWords a len b (DesignPIR.WordRAM.pack W bits).length)
    (hx : PackedTableAt W x b bits) : PackedTableAt W y b bits := by
  intro j hj
  rw [h _ (outside_words_of_disjoint hab hj), hx j hj]

private def powerRegs (d q k : ℕ) (x : Data 32) : Prop :=
  x.regs degree = d ∧ x.regs alphabet = q ∧ x.regs one = 1 ∧
    x.regs stage = k ∧ x.regs count = q ^ k

/-- The exponent loop computes the input logical length. -/
theorem tabulate_power_exec {W d q : ℕ} {x : Data 32} (hq : 0 < q) (hd : Fits W d)
    (hqpow : Fits W (q ^ d)) (hdegree : x.regs degree = d) (halphabet : x.regs alphabet = q)
    (hone : x.regs one = 1) (hstage : x.regs stage = 0) (hcount : x.regs count = 1) :
    ∃ y, ExecWithin W (.loop (.lt stage degree) tabulatePowerStep) x y (4 * d + 2) ∧
      y.regs count = q ^ d ∧ y.regs stage = d ∧ y.mem = x.mem := by
  let P (k : ℕ) (y : Data 32) := powerRegs d q k y ∧ y.mem = x.mem
  have hstart : P (x.regs stage) x := by
    simp [P, powerRegs, hdegree, halphabet, hone, hstage, hcount]
  have hb : ∀ y, P (y.regs stage) y → y.regs stage < d →
      ∃ z, ExecWithin W tabulatePowerStep y z 2 ∧ P (y.regs stage + 1) z ∧
        z.regs stage = y.regs stage + 1 := by
    intro y hy hlt
    rcases hy with ⟨⟨heg, hea, heo, -, hec⟩, hem⟩
    have hf : Fits W (q ^ y.regs stage * q) := by
      rw [← pow_succ]
      exact hqpow.of_le (Nat.pow_le_pow_right hq (by omega))
    have hinc := hd.of_le (show y.regs stage + 1 ≤ d by omega)
    unfold tabulatePowerStep
    wram_exec [heg, hea, heo, hec, hf, hinc]
    wram_simp [P, powerRegs, heg, hea, heo, hec, hem, pow_succ]
  obtain ⟨y, he, hy, -⟩ := ExecWithin.loop_count (T := 2) (N := d)
      (body := tabulatePowerStep) P (fun y hy => hy.1.1) hb (by omega : x.regs stage ≤ d) hstart
  exact ⟨y, he.mono (by rw [hstage]; omega), hy.1.2.2.2.2, hy.1.2.2.2.1, hy.2⟩
/-- Starting registers for the loop that unpacks the input array. -/
def TabulateUnpackRegs (W a tmp n i : ℕ) (x : Data 32) : Prop :=
  x.regs wordSize = W ∧ x.regs arrayBase = a ∧ x.regs scratchBase = tmp ∧
    x.regs count = n ∧ x.regs one = 1 ∧ x.regs two = 2 ∧ x.regs entry = i

/-- Unpacking one input-array bit for the scratch table. -/
private theorem tabulate_unpack_step_exec {W a tmp n i : ℕ} {x : Data 32} {bits : Bits n}
    (hW : 2 ≤ W) (ha : Fits W (a + n)) (htmp : Fits W (tmp + n))
    (hx : PackedTableAt W x a bits) (hr : TabulateUnpackRegs W a tmp n i x) (hi : i < n) :
    ∃ y, ExecWithin W tabulateUnpackStep x y 9 ∧
      TabulateUnpackRegs W a tmp n (i + 1) y ∧ y.mem = (x.write (tmp + i) (bits ⟨i, hi⟩).val).mem := by
  rcases hr with ⟨hw, hbase, hscratch, hcount, hone, htwo, hindex⟩
  have hread := packed_table_at_bit hx (by omega) ⟨i, hi⟩
  have hindexw := ha.of_le (show i + 1 ≤ a + n by omega)
  have hdiv := hindexw.of_le ((Nat.div_le_self i W).trans (by omega))
  have hmod := hindexw.of_le ((Nat.mod_le i W).trans (by omega))
  have had := ha.of_le (Nat.add_le_add_left ((Nat.div_le_self i W).trans (by omega)) a)
  have hswrite := htmp.of_le (show tmp + i ≤ tmp + n by omega)
  have hpacked : Fits W (x.mem (a + i / W)) := by
    have hwlt := div_lt_length_pack (by omega : 1 ≤ W) bits (⟨i, hi⟩ : Fin n)
    rw [hx _ hwlt, List.getD_eq_getElem _ _ hwlt]
    exact pack_lt _ (List.getElem_mem _)
  have hshift := hpacked.of_le (Nat.shiftRight_le _ (i % W))
  have h2 : Fits W 2 := by
    unfold Fits
    exact (by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right (by decide) hW)
  have hlast := h2.of_le (Nat.le_of_lt (Nat.mod_lt (x.mem (a + i / W) >>> (i % W)) (by decide : 0 < 2)))
  unfold tabulateUnpackStep
  wram_exec [hw, hbase, hscratch, hcount, hone, htwo, hindex,
    hindexw, hdiv, hmod, had, hswrite, hshift, hlast]
  wram_simp [TabulateUnpackRegs, hw, hbase, hscratch, hcount, hone, htwo, hindex, hread]

/-- The initial scratch array contains the alphabet table, with one bit per word. -/
theorem tabulate_unpack_exec {W a tmp n : ℕ} {x : Data 32} {bits : Bits n}
    (hW : 2 ≤ W) (ha : Fits W (a + n)) (htmp : Fits W (tmp + n))
    (hsep : DisjointWords tmp n a (DesignPIR.WordRAM.pack W bits).length)
    (hx : PackedTableAt W x a bits) (hr : TabulateUnpackRegs W a tmp n 0 x) :
    ∃ y, ExecWithin W (.loop (.lt entry count) tabulateUnpackStep) x y (11 * n + 2) ∧
      (∀ i : Fin n, y.mem (tmp + i) = (bits i).val) ∧ FrameWords x y tmp n := by
  let P (i : ℕ) (y : Data 32) := TabulateUnpackRegs W a tmp n i y ∧
    (∀ j < i, y.mem (tmp + j) = (bitAt bits j).val) ∧ FrameWords x y tmp n
  have hstart : P (x.regs entry) x := by
    refine ⟨by simpa only [hr.2.2.2.2.2.2] using hr, ?_, fun _ _ => rfl⟩
    simp [hr.2.2.2.2.2.2]
  have hb : ∀ y, P (y.regs entry) y → y.regs entry < n →
      ∃ z, ExecWithin W tabulateUnpackStep y z 9 ∧ P (y.regs entry + 1) z ∧
        z.regs entry = y.regs entry + 1 := by
    intro y hy hi
    have hr' := hy.1
    have hpacked := packed_table_at_frame hy.2.2 hsep hx
    obtain ⟨z, hz, hzr, hzm⟩ := tabulate_unpack_step_exec hW ha htmp hpacked hr' hi
    refine ⟨z, hz, ⟨hzr, ?_, ?_⟩, hzr.2.2.2.2.2.2⟩
    · intro j hj
      rw [hzm]
      by_cases h : j = y.regs entry
      · subst h
        rw [Data.write_mem_self]
        simp [bitAt, hi]
      · rw [Data.write_mem_of_ne (by omega)]
        exact hy.2.1 j (by omega)
    · refine frame_words_trans hy.2.2 fun b hb => ?_
      rw [hzm]
      exact frame_words_of_write hi b hb
  obtain ⟨y, he, hy, -⟩ := ExecWithin.loop_count (T := 9) (N := n) (body := tabulateUnpackStep)
      P (fun y hp => hp.1.2.2.2.1) hb (by rw [hr.2.2.2.2.2.2]; omega) hstart
  refine ⟨y, he.mono (by rw [hr.2.2.2.2.2.2]; omega), fun i => ?_, hy.2.2⟩
  simpa only [bitAt_fin] using hy.2.1 i i.isLt
/-- Starting registers for the loop that packs the output array. -/
def TabulatePackRegs (W src out n i : ℕ) (x : Data 32) : Prop :=
  x.regs wordSize = W ∧ x.regs source = src ∧ x.regs outputBase = out ∧
    x.regs resultCount = n ∧ x.regs one = 1 ∧ x.regs zero = 0 ∧ x.regs entry = i

private theorem tabulate_pack_step_exec {W src out n i : ℕ} {x : Data 32} {bits : Bits n}
    (hW : 0 < W) (hs : Fits W (src + n)) (ho : Fits W (out + n))
    (hx : ∀ j : Fin n, x.mem (src + j) = (bits j).val)
    (hp : PackedPrefixAt W x out bits i) (hr : TabulatePackRegs W src out n i x) (hi : i < n) :
    ∃ y, ExecWithin W tabulatePackStep x y 13 ∧
      TabulatePackRegs W src out n (i + 1) y ∧
      PackedPrefixAt W y out bits (i + 1) ∧
      FrameWords x y out (DesignPIR.WordRAM.pack W bits).length := by
  rcases hr with ⟨hw, hsrc, hout, hcount, hone, hzero, hentry⟩
  have hi' : Fits W (i + 1) := hs.of_le (by omega)
  have haddr := hs.of_le (show src + i ≤ src + n by omega)
  have haddro := ho.of_le (show out + i / W ≤ out + n by have := Nat.div_le_self i W; omega)
  have hoff := hi'.of_le ((Nat.mod_le i W).trans (by omega))
  have hword := hi'.of_le ((Nat.div_le_self i W).trans (by omega))
  have hread := hx ⟨i, hi⟩
  have hrem := Nat.mod_lt i hW
  have hdm := Nat.div_add_mod' i W
  have hwrite : Fits W (packedWordPrefix W bits (i / W) (i % W + 1)) :=
    (packed_word_prefix_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hnext :
      packedWordPrefix W bits (i / W) (i % W + 1) =
        (if i % W = 0 then 0 else x.mem (out + i / W)) + ((bits ⟨i, hi⟩).val <<< (i % W)) := by
    rw [packed_word_prefix_succ, packed_prefix_at_read hW hp, hdm]
    simp [bitAt, hi, Nat.shiftLeft_eq]
  have hshift : Fits W ((bits ⟨i, hi⟩).val <<< (i % W)) := by
    apply hwrite.of_le
    rw [hnext]
    exact Nat.le_add_left _ _
  have hfinal : PackedPrefixAt W
      (x.write (out + i / W) (packedWordPrefix W bits (i / W) (i % W + 1))) out bits (i+1) :=
    packed_prefix_at_step hW hp
  have hframe : FrameWords x
      (x.write (out + i / W) (packedWordPrefix W bits (i / W) (i % W + 1)))
      out (DesignPIR.WordRAM.pack W bits).length :=
    frame_words_of_write (div_lt_length_pack (by omega) bits ⟨i, hi⟩)
  unfold tabulatePackStep
  by_cases he : i % W = 0
  · have hfit : Fits W (0 + ((bits ⟨i, hi⟩).val <<< (i % W))) := by
      rw [hnext, ite_eq_left he] at hwrite
      exact hwrite
    wram_exec [hw, hsrc, hout, hcount, hone, hzero, hentry, hread,
      hi', haddr, haddro, hoff, hword, hshift, hfit]
    wram_simp [TabulatePackRegs, hw, hsrc, hout, hcount, hone, hzero, hentry,
      he]
    have hnext' : packedWordPrefix W bits (i / W) 1 = (bits ⟨i, hi⟩).val <<< 0 := by
      simpa only [he, ite_true, zero_add] using hnext
    rw [he, zero_add, hnext'] at hfinal hframe
    simp only [PackedPrefixAt, FrameWords, Data.write_mem] at hfinal hframe ⊢
    exact ⟨hfinal, hframe⟩
  · have hfit : Fits W (x.mem (out + i / W) + ((bits ⟨i, hi⟩).val <<< (i % W))) := by
      rw [hnext, ite_eq_right he] at hwrite
      exact hwrite
    wram_exec [hw, hsrc, hout, hcount, hone, hzero, hentry, hread,
      hi', haddr, haddro, hoff, hword, hshift, hfit]
    wram_simp [TabulatePackRegs, hw, hsrc, hout, hcount, hone, hzero, hentry,
      he]
    simp only [PackedPrefixAt, FrameWords, Data.write_mem, hnext, he, ite_false] at hfinal hframe ⊢
    exact ⟨hfinal, hframe⟩

/-- Pack the scratch result into an allocated output region in logical-length time. -/
theorem tabulate_pack_exec {W src out n : ℕ} {x : Data 32} {bits : Bits n}
    (hW : 0 < W) (hs : Fits W (src + n)) (ho : Fits W (out + n))
    (hsep : DisjointWords out (DesignPIR.WordRAM.pack W bits).length src n)
    (hx : ∀ j : Fin n, x.mem (src + j) = (bits j).val) (hr : TabulatePackRegs W src out n 0 x) :
    ∃ y, ExecWithin W (.loop (.lt entry resultCount) tabulatePackStep) x y (15 * n + 2) ∧
      PackedTableAt W y out bits ∧ FrameWords x y out (DesignPIR.WordRAM.pack W bits).length := by
  let P (i : ℕ) (y : Data 32) := TabulatePackRegs W src out n i y ∧
    PackedPrefixAt W y out bits i ∧ FrameWords x y out (DesignPIR.WordRAM.pack W bits).length
  have hstart : P (x.regs entry) x := by
    refine ⟨by simpa only [hr.2.2.2.2.2.2] using hr, ?_, fun _ _ => rfl⟩
    simp [PackedPrefixAt, hr.2.2.2.2.2.2]
  have hb : ∀ y, P (y.regs entry) y → y.regs entry < n →
      ∃ z, ExecWithin W tabulatePackStep y z 13 ∧ P (y.regs entry + 1) z ∧
        z.regs entry = y.regs entry + 1 := by
    intro y hy hi
    have hread (j : Fin n) : y.mem (src + j) = (bits j).val :=
      (hy.2.2 _ (outside_words_of_disjoint hsep j.isLt)).trans (hx j)
    obtain ⟨z, hze, hzr, hzp, hzf⟩ := tabulate_pack_step_exec hW hs ho hread hy.2.1 hy.1 hi
    exact ⟨z, hze, ⟨hzr, hzp, frame_words_trans hy.2.2 hzf⟩, hzr.2.2.2.2.2.2⟩
  obtain ⟨y, hey, hy, -⟩ := ExecWithin.loop_count (T := 13) (N := n) (body := tabulatePackStep)
      P (fun y hp => hp.1.2.2.2.1) hb (by rw [hr.2.2.2.2.2.2]; omega) hstart
  exact ⟨y, hey.mono (by rw [hr.2.2.2.2.2.2]; omega), packed_prefix_at_final hW hy.2.1, hy.2.2⟩
end DesignPIR.Lib.Tables

