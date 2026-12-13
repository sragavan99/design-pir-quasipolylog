import DesignPIR.Lib.TreeClient.MonomialTable
import DesignPIR.Lib.RamKit.PackedUpdate
import CslibFrontier.Computability.WordRAM.Allocation

namespace DesignPIR.Lib.TreeClient

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.Lib.RamKit

private def unpackBody : Code Basis.standard 10 :=
  .seq (readBitCode 5 0 4 6 7 8) <|
    .seq (.op (.bin .add 9 1 4)) <|
    .seq (.op (.store 9 5)) <|
    .op (.bin .add 4 4 3)

/-- Read an aligned packed bit vector into one word per bit. Register 0 is the packed base, 1
is the unpacked destination, and 2 is the logical bit length. -/
def unpackCode : Code Basis.standard 10 :=
  .seq (.op (.const 3 1)) <|
    .seq (.op (.const 4 0)) <|
    .loop (.lt 4 2) unpackBody

private def UnpackInvariant {W N : ℕ} (xs : Bits N) (x : Data 10) (i : ℕ) (y : Data 10) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = N ∧ y.regs 3 = 1 ∧
  y.regs 4 = i ∧ Block.HoldsList (x.regs 0) (pack W xs) y.mem ∧
  (∀ j : Fin N, j.val < i → y.mem (x.regs 1 + j.val) = (xs j).val) ∧
  (∀ addr, Outside (x.regs 1) i addr → y.mem addr = x.mem addr)

theorem unpackCode_execWithin {W N : ℕ} (xs : Bits N) (x : Data 10)
    (hW : 0 < W) (hLen : x.regs 2 = N) (ha : Fits W (x.regs 1 + N))
    (hDisjoint : x.regs 0 + (pack W xs).length ≤ x.regs 1)
    (hPack : Block.HoldsList (x.regs 0) (pack W xs) x.mem) :
    ∃ y, ExecWithin W unpackCode x y (13 * N + 4) ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = N ∧ BitsAt (x.regs 1) y.mem xs ∧
      (∀ addr, Outside (x.regs 1) N addr → y.mem addr = x.mem addr) := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  apply WP.exists_execWithin
  unfold unpackCode
  wram_exec [hOne]
  apply WP.name
  intro start hStart
  have hInit : UnpackInvariant (W := W) xs x (start.regs 4) start := by
    subst start
    wram_simp [UnpackInvariant, hLen]
    exact ⟨hPack, fun _ h => h.elim, fun _ _ => trivial⟩
  have hZero : start.regs 4 = 0 := by subst start; wram_simp
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := unpackBody) (index := 4) (limit := 2)
    (T := 11) (UnpackInvariant (W := W) xs x) (fun _ h => h.2.2.1) (by
      intro s hS hs
      obtain ⟨h0, h1, h2, h3, _, hSrc, hPrefix, hMem⟩ := hS
      let i : Fin N := ⟨s.regs 4, hs⟩
      have hiVal : i.val = s.regs 4 := rfl
      have hiFit : Fits W i.val := ha.of_le (by omega)
      have hPackedAddr : Fits W (s.regs 0 + i.val / W) := by
        have hWord := div_lt_pack_length hW xs i
        exact ha.of_le (by omega)
      have hSrc' : Block.HoldsList (s.regs 0) (pack W xs) s.mem := h0.symm ▸ hSrc
      obtain ⟨u, hu, hu5, hu0, hu4, huMem, huFrame⟩ :=
        read_bit_code_exec_of_pack (dst := 5) (base := 0) (index := 4) (width := 6) (addr := 7)
          (offset := 8) (by decide) hW i rfl hiFit hSrc' hPackedAddr
      have hu1 := (huFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
      have hu2 := (huFrame 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2
      have hu3 := (huFrame 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h3
      have hd : Fits W (x.regs 1 + i.val) := ha.of_le (by omega)
      have hInc : Fits W (i.val + 1) := ha.of_le (by omega)
      apply WP.exists_execWithin
      unfold unpackBody
      apply WP.seq
      apply WP.of_execWithin hu.within
      wram_exec [hu1, hu2, hu3, hu4, hu5, hd, hInc]
      wram_simp [UnpackInvariant, hu0, h0, hu1, hu2, hu3, hu4, huMem, hu5]
      refine ⟨⟨rfl, ?_, ?_, ?_⟩, rfl⟩
      · apply hSrc.frame
        intro a hge hlt
        exact Function.update_of_ne (by omega) _ _
      · intro j hj
        change Function.update u.mem (x.regs 1 + i.val) (xs i).val (x.regs 1 + j.val) = _
        rw [huMem]
        by_cases hEq : j = i
        · subst j
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne (by have := Fin.val_ne_of_ne hEq; omega)]
          exact hPrefix j (by
            have hNe : j.val ≠ i.val := Fin.val_ne_of_ne hEq
            rw [hiVal] at hNe
            omega)
      · intro addr hOut
        change Function.update u.mem (x.regs 1 + i.val) (xs i).val addr = _
        rw [huMem]
        unfold Outside at hOut
        rw [Function.update_of_ne (by rw [hiVal]; omega)]
        exact hMem addr (by unfold Outside; omega)) (by omega) hInit
  obtain ⟨h0, h1, h2, _, _, _, hPrefix, hMem⟩ := hy
  exact WP.of_execWithin he ⟨by simp [hZero, Nat.mul_comm], h0, h1, h2,
    fun j => hPrefix j j.isLt, hMem⟩

private def packWriteBody : Code Basis.standard 12 :=
  .seq (.op (.bin .add 5 0 3)) <|
    .seq (.op (.load 6 5)) <|
    .seq (writeBitCode 1 3 6 7 8 9 10 11) <|
    .op (.bin .add 3 3 4)

private def packWriteLoop : Code Basis.standard 12 :=
  .loop (.lt 3 2) packWriteBody

/-- Pack an unpacked bit vector and clear the last word's padding. The source and destination
are in registers 0 and 1, and the bit length is in 2. -/
def packBitsCode : Code Basis.standard 12 :=
  .seq (packedWordCountCode 5 2 7 8 9) <|
    .seq (.op (.bin .add 7 1 5)) <|
    .seq (.op (.copy 8 1)) <|
    .seq (.op (.const 3 0)) <|
    .seq (.op (.const 4 1)) <|
    .seq (zeroFill 8 7 3 4) packWriteLoop

private def prefixBits {N : ℕ} (xs : Bits N) (i : ℕ) : Bits N :=
  fun j => if j.val < i then xs j else 0

private theorem prefixBits_succ {N : ℕ} (xs : Bits N) (i : Fin N) :
    prefixBits xs (i.val + 1) = Function.update (prefixBits xs i.val) i (xs i) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [prefixBits]
  · have hNe := Fin.val_ne_of_ne he
    rw [Function.update_of_ne he]
    unfold prefixBits
    simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]

private def PackInvariant {W N : ℕ} (xs : Bits N) (x : Data 12) (i : ℕ) (y : Data 12) : Prop :=
  y.regs 0 = x.regs 0 ∧ y.regs 1 = x.regs 1 ∧ y.regs 2 = N ∧ y.regs 3 = i ∧ y.regs 4 = 1 ∧
  Block.HoldsList (x.regs 1) (pack W (prefixBits xs i)) y.mem ∧
  (∀ addr, Outside (x.regs 1) (packedWordCount W N) addr → y.mem addr = x.mem addr)

private theorem packWriteLoop_execWithin {W N : ℕ} (xs : Bits N) (x : Data 12)
    (hW : 0 < W) (hSrcFit : Fits W (x.regs 0 + N))
    (hOutFit : Fits W (x.regs 1 + packedWordCount W N))
    (hDisjoint : x.regs 0 + N ≤ x.regs 1 ∨ x.regs 1 + packedWordCount W N ≤ x.regs 0)
    (hSrc : BitsAt (x.regs 0) x.mem xs)
    {z : Data 12} (hInit : PackInvariant (W := W) xs x 0 z) :
    ∃ y, ExecWithin W packWriteLoop z y (17 * N + 2) ∧
      PackInvariant (W := W) xs x N y := by
  have hZero := hInit.2.2.2.1
  obtain ⟨y, he, hy, _⟩ := ExecWithin.loop_count (body := packWriteBody) (index := 3) (limit := 2)
    (T := 15) (PackInvariant (W := W) xs x) (fun _ h => h.2.2.1) (by
      intro s hs hi
      obtain ⟨h0, h1, h2, _, h4, hOld, hFrame⟩ := hs
      let i : Fin N := ⟨s.regs 3, hi⟩
      have hRead : s.mem (x.regs 0 + i.val) = (xs i).val := by
        rw [hFrame]
        · exact hSrc i
        · unfold Outside
          omega
      have hLoadAddr : Fits W (x.regs 0 + i.val) := hSrcFit.of_le (by omega)
      have hInc : Fits W (i.val + 1) := hSrcFit.of_le (by omega)
      have hIndexFit : Fits W i.val := hSrcFit.of_le (by omega)
      have hWord : i.val / W < (pack W (prefixBits xs i.val)).length := div_lt_pack_length hW _ i
      have hWord' : i.val / W < packedWordCount W N := (length_pack hW _ ▸ hWord)
      have hFit : Fits W (s.mem (x.regs 1 + i.val / W)) := by
        rw [hOld.get _ hWord]
        exact pack_fits _ (List.getElem_mem hWord)
      apply WP.exists_execWithin
      unfold packWriteBody
      apply WP.seq
      refine WP.bin h0 (show s.regs 3 = i.val by rfl) rfl hLoadAddr ?_
      apply WP.seq
      refine WP.load (by wram_simp) hRead ?_
      apply WP.name
      intro u hu
      have hu1 : u.regs 1 = x.regs 1 := by subst u; wram_simp [h1]
      have hu3 : u.regs 3 = i.val := by subst u; wram_simp; rfl
      have hu6 : u.regs 6 = (xs i).val := by subst u; wram_simp [hRead]
      have huMem : u.mem = s.mem := by subst u; rfl
      have hFits : Fits W (u.regs 1 + u.regs 3 / W) := hOutFit.of_le (by rw [hu1, hu3]; omega)
      have hFitsWord : Fits W (u.mem (u.regs 1 + u.regs 3 / W)) := by rwa [hu1, hu3, huMem]
      obtain ⟨v, hv, hvMem, hv1, hv3, _, hvFrame⟩ :=
        write_bit_code_exec (base := 1) (index := 3) (src := 6) (width := 7) (addr := 8)
          (offset := 9) (mask := 10) (word := 11) (by decide) hW (hu3.symm ▸ hIndexFit) hFits
          hFitsWord (hu6.symm ▸ ZMod.val_lt (xs i))
      have hv0 : v.regs 0 = x.regs 0 := by
        rw [hvFrame 0 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        subst u
        wram_simp [h0]
      have hv2 : v.regs 2 = N := by
        rw [hvFrame 2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        subst u
        wram_simp [h2]
      have hv4 : v.regs 4 = 1 := by
        rw [hvFrame 4 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]
        subst u
        wram_simp [h4]
      apply WP.seq
      apply WP.of_execWithin hv.within
      wram_exec [hv3, hu3, hv4, hInc]
      wram_simp [PackInvariant, hv0, hv1, hu1, hv2, hv4, hvMem, hu3, hu6, huMem]
      refine ⟨⟨rfl, ?_, ?_⟩, rfl⟩
      · rw [prefixBits_succ xs i]
        exact holds_pack_write_bit hW hOld i (xs i)
      · intro addr hOut
        have hDiff : addr ≠ x.regs 1 + i.val / W := by
          intro he
          rcases hOut with hLeft | hRight
          · rw [he] at hLeft
            exact (Nat.le_add_right _ _).not_gt hLeft
          · rw [he] at hRight
            exact (Nat.add_lt_add_left hWord' _).not_ge hRight
        rw [write_bit_outside_word _ hDiff]
        exact hFrame addr hOut) (by omega) (hZero.symm ▸ hInit)
  exact ⟨y, by simpa [packWriteLoop, hZero, Nat.mul_comm] using he, hy⟩

theorem packBitsCode_execWithin {W N : ℕ} (xs : Bits N) (x : Data 12) (hW : 0 < W)
    (hLen : x.regs 2 = N) (hSrcFit : Fits W (x.regs 0 + N))
    (hOutFit : Fits W (x.regs 1 + packedWordCount W N))
    (hDisjoint : x.regs 0 + N ≤ x.regs 1 ∨ x.regs 1 + packedWordCount W N ≤ x.regs 0)
    (hSrc : BitsAt (x.regs 0) x.mem xs) :
    ∃ y, ExecWithin W packBitsCode x y (21 * N + 16) ∧ y.regs 0 = x.regs 0 ∧
      y.regs 1 = x.regs 1 ∧ y.regs 2 = N ∧ Block.HoldsList (x.regs 1) (pack W xs) y.mem ∧
      (∀ addr, Outside (x.regs 1) (packedWordCount W N) addr → y.mem addr = x.mem addr) := by
  have hOne : Fits W 1 := Nat.one_lt_two_pow (by omega)
  have hLenFits : Fits W (x.regs 2) := hSrcFit.of_le (by omega)
  obtain ⟨v, hv, hv5, hv2, hvMem, hvFrame⟩ :=
    packed_word_count_code_exec_within (dst := 5) (len := 2) (width := 7) (rem := 8) (scratch := 9)
      (by decide) hW hLenFits
  have hv0 := hvFrame 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hv1 := hvFrame 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  apply WP.exists_execWithin
  unfold packBitsCode
  apply WP.seq
  apply WP.of_execWithin hv
  wram_exec [hv5, hv2, hLen, hv1, hOutFit, hOne]
  apply WP.name
  intro u hu
  have hu7 : u.regs 7 = x.regs 1 + packedWordCount W N := by
    subst u
    wram_simp [hv5, hv2, hLen, hv1]
  have hu8 : u.regs 8 = x.regs 1 := by subst u; wram_simp [hv1]
  have hu3 : u.regs 3 = 0 := by subst u; wram_simp
  have hu4 : u.regs 4 = 1 := by subst u; wram_simp
  have hClear := zeroFill_exec (cur := 8) (stop := 7) (zero := 3) (one := 4)
    (by decide) (by decide) (by decide) hu3 hu4 (by omega : u.regs 8 ≤ u.regs 7)
    (hu7.symm ▸ hOutFit)
  let z : Data 12 := ⟨Function.update u.regs 8 (u.regs 7),
    clear u.mem (u.regs 8) (u.regs 7 - u.regs 8)⟩
  have hzMem : z.mem = clear x.mem (x.regs 1) (packedWordCount W N) := by
    have huMem : u.mem = x.mem := by subst u; exact hvMem
    simp [z, hu7, hu8, huMem]
  have hInit : PackInvariant (W := W) xs x 0 z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · subst u
      simp [z, hv0, wram_simps]
    · subst u
      simp [z, hv1, wram_simps]
    · subst u
      simp [z, hv2, hLen, wram_simps]
    · simp [z, hu3]
    · simp [z, hu4]
    · intro j
      have hWord : j.val < packedWordCount W N := by
        rw [← length_pack hW (prefixBits xs 0)]
        exact j.isLt
      change z.mem (x.regs 1 + j.val) = (pack W (prefixBits xs 0))[j.val]
      have hOwn : (Block.mk (x.regs 1) (packedWordCount W N)).Owns (x.regs 1 + j.val) := by
        change x.regs 1 ≤ x.regs 1 + j.val ∧ x.regs 1 + j.val < x.regs 1 + packedWordCount W N
        omega
      rw [hzMem, clear_of_owns hOwn]
      simp [pack, prefixBits]
    · intro addr hOut
      rw [hzMem, clear_of_not_owns]
      unfold Outside at hOut
      change ¬ (x.regs 1 ≤ addr ∧ addr < x.regs 1 + packedWordCount W N)
      omega
  obtain ⟨y, hy, h0, h1, h2, _, _, hPack, hMemory⟩ :=
    packWriteLoop_execWithin xs x hW hSrcFit hOutFit hDisjoint hSrc hInit
  have hXs : prefixBits xs N = xs := by funext j; simp [prefixBits, j.isLt]
  rw [hXs] at hPack
  apply WP.of_execWithin hClear.within
  have hWords := packed_word_count_le hW N
  exact WP.of_execWithin hy ⟨by rw [hu7, hu8]; omega, h0, h1, h2, hPack, hMemory⟩

end DesignPIR.Lib.TreeClient
