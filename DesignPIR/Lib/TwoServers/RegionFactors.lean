import DesignPIR.Lib.Tables.TabulateLoops
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-! # Packed factor tables for region preprocessing -/

namespace DesignPIR.Lib.TwoServers

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Tables

/-- The caller writes block, summary and letter to the first three slots and reads the
single factor bit from the result slot after the call. The result may reuse an input slot. -/
structure RegionFactorOracleRegs (r : ℕ) where
  block : Fin r
  summary : Fin r
  letter : Fin r
  result : Fin r

/-- The registers visible to the factor evaluator. The first sixteen registers belong to
the table emitter. -/
def regionFactorOracleBank (r : ℕ) (i : Fin r) : Fin (r + 16) :=
  ⟨16 + i.val, by have := i.isLt; omega⟩

theorem region_factor_oracle_bank_injective (r : ℕ) :
    Function.Injective (regionFactorOracleBank r) := by
  intro i j h
  apply Fin.ext
  have h' := congrArg Fin.val h
  simp only [regionFactorOracleBank] at h'
  omega

/-- The state after loading the evaluator's three argument registers. -/
def setFactorArgs {r : ℕ} (slots : RegionFactorOracleRegs r) (x : Data r) (ν h σ : ℕ) : Data r :=
  ((x.set slots.block ν).set slots.summary h).set slots.letter σ

namespace FactorEmitReg

variable {r : ℕ}

abbrev degree : Fin (r + 16) := ⟨0, by omega⟩
abbrev alphabet : Fin (r + 16) := ⟨1, by omega⟩
abbrev summaryWidth : Fin (r + 16) := ⟨2, by omega⟩
abbrev base : Fin (r + 16) := ⟨3, by omega⟩
abbrev wordSize : Fin (r + 16) := ⟨4, by omega⟩
abbrev bitCount : Fin (r + 16) := ⟨5, by omega⟩
abbrev wordCount : Fin (r + 16) := ⟨6, by omega⟩
abbrev block : Fin (r + 16) := ⟨7, by omega⟩
abbrev index : Fin (r + 16) := ⟨8, by omega⟩
abbrev dest : Fin (r + 16) := ⟨9, by omega⟩
abbrev addr : Fin (r + 16) := ⟨10, by omega⟩
abbrev offset : Fin (r + 16) := ⟨11, by omega⟩
abbrev bit : Fin (r + 16) := ⟨12, by omega⟩
abbrev acc : Fin (r + 16) := ⟨13, by omega⟩
abbrev one : Fin (r + 16) := ⟨14, by omega⟩
abbrev zero : Fin (r + 16) := ⟨15, by omega⟩

end FactorEmitReg

open FactorEmitReg

private def regionFactorStore {r : ℕ} : Code Basis.standard (r + 16) :=
  ram[
    offset ← index % wordSize; bit ← bit <<< offset;
    addr ← index / wordSize; addr ← dest + addr;
    if offset = zero then [acc ← #0] else [acc ← *addr];
    acc ← acc + bit; *addr ← acc; index ← index + one
  ]

private def regionFactorBit {r : ℕ} (oracle : Code Basis.standard r)
    (slots : RegionFactorOracleRegs r) : Code Basis.standard (r + 16) :=
  let blockArg := regionFactorOracleBank r slots.block
  let summaryArg := regionFactorOracleBank r slots.summary
  let letterArg := regionFactorOracleBank r slots.letter
  let result := regionFactorOracleBank r slots.result
  ram[
    blockArg ← block; summaryArg ← index / alphabet; letterArg ← index % alphabet;
    ⟪oracle.rename (regionFactorOracleBank r)⟫;
    bit ← result; ⟪regionFactorStore⟫
  ]

private def regionFactorTable {r : ℕ} (oracle : Code Basis.standard r)
    (slots : RegionFactorOracleRegs r) : Code Basis.standard (r + 16) :=
  ram[
    index ← #0;
    while index < bitCount do [⟪regionFactorBit oracle slots⟫];
    dest ← dest + wordCount; block ← block + one
  ]

/-- Fill the packed factor tables from the factor-bit evaluator. Registers 0–3 hold the
block count, alphabet size, summary width and output base. Each table starts at the
next word boundary; its logical bit at `h * q + σ` is supplied by the evaluator. -/
def regionFactorsCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : RegionFactorOracleRegs r) : Code Basis.standard (r + 16) :=
  ram[
    one ← #1; zero ← #0; wordSize ← width%;
    bitCount ← one <<< summaryWidth; bitCount ← bitCount * alphabet;
    wordCount ← bitCount - one; wordCount ← wordCount / wordSize; wordCount ← wordCount + one;
    block ← #0; dest ← base;
    while block < degree do [⟪regionFactorTable oracle slots⟫]
  ]


/-- Preconditions and the supplied evaluator contract for one sequence of factor tables.
The invariant can describe precomputed data in memory or registers. The evaluator may
change its scratch region, and word-sized output stores must preserve the invariant. -/
structure RegionFactorSpec {r : ℕ} (W d q μ phi scratch scratchWords evalCost : ℕ)
    (Φ : Fin d → Bits (2 ^ μ * q)) (oracle : Code Basis.standard r)
    (slots : RegionFactorOracleRegs r) (invariant : Data r → Prop) : Prop where
  width_pos : 0 < W
  alphabet_pos : 0 < q
  degree_fits : Fits W d
  table_bits_fit : Fits W (2 ^ μ * q)
  output_end_fits : Fits W (phi + d * tableWords W (2 ^ μ * q))
  separate : DisjointWords scratch scratchWords phi (d * tableWords W (2 ^ μ * q))
  oracle_exec : ∀ (z : Data r) (ν : Fin d) (h : Fin (2 ^ μ)) (σ : Fin q), invariant z →
    ∃ z' t, Exec W oracle (setFactorArgs slots z ν h σ) z' t ∧ t ≤ evalCost ∧
      z'.regs slots.result = (Φ ν (finProdFinEquiv (h, σ))).val ∧
      invariant z' ∧ FrameWords z z' scratch scratchWords
  output_store : ∀ (z : Data r) {j v : ℕ}, invariant z →
    phi ≤ j → j < phi + d * tableWords W (2 ^ μ * q) → Fits W v → invariant (z.write j v)

private theorem region_factor_bank_ne {r : ℕ} {i : Fin (r + 16)} (hi : i.val < 16) (j : Fin r) :
    regionFactorOracleBank r j ≠ i := by
  intro h
  have h' := congrArg Fin.val h
  simp only [regionFactorOracleBank] at h'
  omega

private theorem factor_packed_prefix_frame {W r n base j scratch scratchWords : ℕ}
    {x y : Data r} {bits : Bits n} (hW : 0 < W) (hj : j ≤ n)
    (hs : DisjointWords scratch scratchWords base (WordRAM.pack W bits).length)
    (hp : PackedPrefixAt W x base bits j) (hf : FrameWords x y scratch scratchWords) :
    PackedPrefixAt W y base bits j := by
  intro k hk
  have hi : k * W < n := hk.trans_le hj
  have hk' := div_lt_length_pack hW bits ⟨k * W, hi⟩
  change k * W / W < (WordRAM.pack W bits).length at hk'
  rw [Nat.mul_div_cancel _ hW] at hk'
  rw [hf _ (outside_words_of_disjoint hs hk'), hp k hk]

private theorem region_factor_store_exec {r W a n i : ℕ}
    {x : Data (r + 16)} {bits : Bits n} (hW : 0 < W)
    (hi : i < n) (hcount : Fits W n) (hEnd : Fits W (a + (WordRAM.pack W bits).length))
    (hp : PackedPrefixAt W x a bits i) (hword : x.regs wordSize = W)
    (hDest : x.regs dest = a) (hIndex : x.regs index = i) (hOne : x.regs one = 1)
    (hZero : x.regs zero = 0) (hBit : x.regs bit = (bits ⟨i, hi⟩).val) :
    ∃ y, ExecWithin W regionFactorStore x y 10 ∧ y.regs index = i + 1 ∧
      y.mem = (x.write (a + i / W) (packedWordPrefix W bits (i / W) (i % W + 1))).mem ∧
      y.comap (regionFactorOracleBank r) =
        (x.comap (regionFactorOracleBank r)).write (a + i / W)
          (packedWordPrefix W bits (i / W) (i % W + 1)) := by
  have hInc : Fits W (i + 1) := hcount.of_le hi
  have hOff := hInc.of_le ((Nat.mod_le i W).trans (by omega))
  have hDiv := hInc.of_le ((Nat.div_le_self i W).trans (by omega))
  have hiw : i / W < (WordRAM.pack W bits).length := div_lt_length_pack hW bits (⟨i, hi⟩ : Fin n)
  have hAddr : Fits W (a + i / W) := hEnd.of_le (by omega)
  have hRem := Nat.mod_lt i hW
  have hDM := Nat.div_add_mod' i W
  have hWrite : Fits W (packedWordPrefix W bits (i / W) (i % W + 1)) :=
    (packed_word_prefix_lt _ _ _ _).trans_le (Nat.pow_le_pow_right (by exact of_decide_eq_true rfl) (by omega))
  have hNext :
      packedWordPrefix W bits (i / W) (i % W + 1) =
        (if i % W = 0 then 0 else x.mem (a + i / W)) + ((bits ⟨i, hi⟩).val <<< (i % W)) := by
    rw [packed_word_prefix_succ, packed_prefix_at_read hW hp, hDM]
    simp [bitAt, hi, Nat.shiftLeft_eq]
  have hShift : Fits W ((bits ⟨i, hi⟩).val <<< (i % W)) := by
    apply hWrite.of_le
    rw [hNext]
    exact Nat.le_add_left _ _
  unfold regionFactorStore
  by_cases he : i % W = 0
  · have hNext' : packedWordPrefix W bits (i / W) 1 = (bits ⟨i, hi⟩).val <<< 0 := by
      simpa only [he, ite_true, zero_add] using hNext
    wram_exec [hword, hDest, hIndex, hOne, hZero, hBit, hInc, hOff, hDiv, hAddr, hShift]
    wram_simp [he, hNext', hIndex, hOne]
    refine Data.ext ?_ rfl
    funext j
    simp only [Data.comap, Function.comp_apply, Data.write_regs_apply]
    wram_simp (disch := first | exact region_factor_bank_ne (by exact of_decide_eq_true rfl) j | omega)
  · have hFit : Fits W (x.mem (a + i / W) + ((bits ⟨i, hi⟩).val <<< (i % W))) := by
      rwa [hNext, ite_eq_right he] at hWrite
    wram_exec [hword, hDest, hIndex, hOne, hZero, hBit, hInc, hOff, hDiv, hAddr, hShift, hFit]
    wram_simp [he, hNext, hIndex, hOne]
    refine Data.ext ?_ rfl
    funext j
    simp only [Data.comap, Function.comp_apply, Data.write_regs_apply]
    wram_simp (disch := first | exact region_factor_bank_ne (by exact of_decide_eq_true rfl) j | omega)



private def RegionBitRegs {r : ℕ} (W q bits ν a j : ℕ) (x : Data (r + 16)) : Prop :=
  x.regs wordSize = W ∧ x.regs alphabet = q ∧ x.regs bitCount = bits ∧
    x.regs block = ν ∧ x.regs dest = a ∧ x.regs index = j ∧ x.regs one = 1 ∧ x.regs zero = 0

private theorem factor_table_end_le {phi ν d L : ℕ} (h : ν < d) :
    phi + ν * L + L ≤ phi + d * L := by
  have hmul := Nat.mul_le_mul_right L h
  rw [Nat.add_one_mul] at hmul
  omega

private theorem factor_table_disjoint {phi ν d L s sn : ℕ}
    (h : DisjointWords s sn phi (d * L)) (hν : ν < d) :
    DisjointWords s sn (phi + ν * L) L := by
  have hend := factor_table_end_le (phi := phi) (L := L) hν
  unfold DisjointWords at *
  omega

private theorem region_factor_bit_exec {r W d q μ phi scratch scratchWords evalCost j : ℕ}
    {Φ : Fin d → Bits (2 ^ μ * q)} {oracle : Code Basis.standard r}
    {slots : RegionFactorOracleRegs r} {invariant : Data r → Prop}
    (h : RegionFactorSpec W d q μ phi scratch scratchWords evalCost Φ oracle slots invariant)
    (ν : Fin d) {x : Data (r + 16)}
    (hr : RegionBitRegs W q (2 ^ μ * q) ν (phi + ν.val * tableWords W (2 ^ μ * q)) j x)
    (hI : invariant (x.comap (regionFactorOracleBank r))) (hj : j < 2 ^ μ * q)
    (hp : PackedPrefixAt W x (phi + ν.val * tableWords W (2 ^ μ * q)) (Φ ν) j) :
    ∃ y, ExecWithin W (regionFactorBit oracle slots) x y (evalCost + 14) ∧
      RegionBitRegs W q (2 ^ μ * q) ν (phi + ν.val * tableWords W (2 ^ μ * q)) (j + 1) y ∧
      invariant (y.comap (regionFactorOracleBank r)) ∧
      PackedPrefixAt W y (phi + ν.val * tableWords W (2 ^ μ * q)) (Φ ν) (j + 1) ∧
      ∀ k, OutsideWords scratch scratchWords k →
        OutsideWords (phi + ν.val * tableWords W (2 ^ μ * q)) (WordRAM.pack W (Φ ν)).length k →
          y.mem k = x.mem k := by
  let len := 2 ^ μ * q
  let L := tableWords W len
  let a := phi + ν.val * L
  let bank := regionFactorOracleBank r
  have hBank := region_factor_oracle_bank_injective r
  have hlen := Nat.mul_pos (by simp : 0 < 2 ^ μ) h.alphabet_pos
  have hpack : (WordRAM.pack W (Φ ν)).length = L := length_pack_eq_table_words h.width_pos hlen _
  have hEnd : Fits W (a + (WordRAM.pack W (Φ ν)).length) := by
    rw [hpack]
    exact h.output_end_fits.of_le (factor_table_end_le ν.isLt)
  have hSep : DisjointWords scratch scratchWords a (WordRAM.pack W (Φ ν)).length := by
    rw [hpack]
    exact factor_table_disjoint h.separate ν.isLt
  let hh : Fin (2 ^ μ) := ⟨j / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj)⟩
  let σ : Fin q := ⟨j % q, Nat.mod_lt _ h.alphabet_pos⟩
  have hpidx : finProdFinEquiv (hh, σ) = ⟨j, hj⟩ :=
    Fin.ext (Nat.mod_add_div j q)
  rcases hr with ⟨hgW, hgq, hgLen, hgBlock, hgA, hgj, hgOne, hgZero⟩
  have hjw := h.table_bits_fit.of_le hj.le
  have hdiv := hjw.of_le (Nat.div_le_self j q)
  have hmod := hjw.of_le (Nat.mod_le j q)
  unfold regionFactorBit
  wram_exec [hgW, hgq, hgLen, hgBlock, hgA, hgj, hgOne, hgZero, hdiv, hmod]
  apply WP.name
  intro called hcalled
  have hArgs : called.comap bank = setFactorArgs slots (x.comap bank) ν hh σ := by
    rw [hcalled]
    change (((x.set (bank slots.block) ν.val).set (bank slots.summary) (j / q)).set
      (bank slots.letter) (j % q)).comap bank = _
    rw [Data.comap_set hBank, Data.comap_set hBank, Data.comap_set hBank]
    rfl
  obtain ⟨calculated, n, hExe, hTime, hValue, hInvariant, hFrame⟩ := h.oracle_exec _ ν hh σ hI
  rw [hpidx] at hValue
  have hsmall : ∃ z, ExecWithin W oracle (called.comap bank) z evalCost ∧
      z.regs slots.result = (Φ ν ⟨j, hj⟩).val ∧ invariant z ∧
        FrameWords (x.comap bank) z scratch scratchWords := by
    rw [hArgs]
    exact ⟨calculated, ⟨n, hTime, hExe⟩, hValue, hInvariant, hFrame⟩
  obtain ⟨out, he, hout, hkeep⟩ := ExecWithin.rename_post hBank hsmall
  have hKeep (i : Fin (r + 16)) (hi : i.val < 16) : out.regs i = x.regs i := by
    rw [hkeep i (region_factor_bank_ne hi)]
    rw [hcalled]
    repeat rw [Data.set_regs_of_ne (Ne.symm (region_factor_bank_ne hi _))]
  have hOutVal : out.regs (bank slots.result) = (Φ ν ⟨j, hj⟩).val := hout.1
  have hOutFrame : FrameWords x out scratch scratchWords := hout.2.2
  have hOutPrefix := factor_packed_prefix_frame h.width_pos hj.le hSep hp hOutFrame
  apply WP.of_execWithin he
  wram_exec [hOutVal]
  apply WP.name
  intro store hstore
  have hStoreKeep (i : Fin (r + 16)) (hi : i.val < 16) (hne : i ≠ bit) :
      store.regs i = x.regs i := by
    rw [hstore, Data.set_regs_of_ne hne]
    exact hKeep i hi
  have hStoreMem : store.mem = out.mem := by rw [hstore]; rfl
  have hStoreI : invariant (store.comap bank) := by
    rw [hstore, Data.comap_set_of_forall_ne _ _ _ (region_factor_bank_ne (by exact of_decide_eq_true rfl))]
    exact hout.2.1
  have hStoreP : PackedPrefixAt W store a (Φ ν) j := by
    unfold PackedPrefixAt at *
    rw [hStoreMem]
    exact hOutPrefix
  have hStoreBit : store.regs bit = (Φ ν ⟨j, hj⟩).val := by
    rw [hstore, Data.set_regs_self]
    exact hOutVal
  have hsW : store.regs wordSize = W := (hStoreKeep _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgW
  have hsDest : store.regs dest = a := (hStoreKeep _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgA
  have hsIndex : store.regs index = j := (hStoreKeep _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgj
  have hsOne : store.regs one = 1 := (hStoreKeep _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgOne
  have hsZero : store.regs zero = 0 := (hStoreKeep _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgZero
  obtain ⟨y, hy, hyIndex, hyMem, hyBank⟩ :=
    region_factor_store_exec h.width_pos hj h.table_bits_fit hEnd hStoreP
      hsW hsDest hsIndex hsOne hsZero hStoreBit
  have hiWord : j / W < (WordRAM.pack W (Φ ν)).length :=
    div_lt_length_pack h.width_pos (Φ ν) (⟨j, hj⟩ : Fin len)
  have hFinishI : invariant (y.comap bank) := by
    rw [hyBank]
    apply h.output_store _ hStoreI
    · change phi ≤ phi + ν.val * L + j / W
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    · have hb := factor_table_end_le (phi := phi) (L := L) ν.isLt
      rw [hpack] at hiWord
      change j / W < L at hiWord
      change phi + ν.val * L + j / W < phi + d * L
      omega
    · exact (packed_word_prefix_lt W (Φ ν) (j / W) (j % W + 1)).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.mod_lt j h.width_pos))
  have hyPack : PackedPrefixAt W y a (Φ ν) (j + 1) := by
    unfold PackedPrefixAt
    rw [hyMem]
    exact packed_prefix_at_step h.width_pos hStoreP
  have hRestore (i : Fin (r + 16)) (hi : i.val < 16) (hne : i ≠ bit)
      (hp : regionFactorStore.Preserves i) : y.regs i = x.regs i :=
    (hy.regs_eq hp).trans (hStoreKeep i hi hne)
  apply WP.of_execWithin hy
  refine ⟨by omega, ?_, hFinishI, hyPack, ?_⟩
  · exact ⟨(hRestore _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgW,
      (hRestore _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgq,
      (hRestore _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgLen,
      (hRestore _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgBlock,
      (hy.regs_eq (i := dest) (by exact of_decide_eq_true rfl)).trans hsDest, hyIndex,
      (hRestore _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgOne,
      (hRestore _ (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl)).trans hgZero⟩
  · intro k hks hka
    change OutsideWords a (WordRAM.pack W (Φ ν)).length k at hka
    have hne : k ≠ a + j / W := by
      rw [hpack] at hka
      unfold OutsideWords at hka
      intro e
      subst k
      rcases hka with hlt | hle
      · exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) hlt
      · have hiWord' : j / W < L := by simpa only [hpack] using hiWord
        exact (Nat.not_le_of_lt hiWord') (Nat.le_of_add_le_add_left hle)
    rw [hyMem, Data.write_mem_of_ne hne, hStoreMem, hOutFrame k hks]



private theorem region_factor_bit_preserves {r : ℕ} (oracle : Code Basis.standard r)
    (slots : RegionFactorOracleRegs r) (i : Fin (r + 16)) (hi : i.val < 16)
    (hb : bit ≠ i) (hs : regionFactorStore.Preserves i) : (regionFactorBit oracle slots).Preserves i := by
  exact ⟨fun h => region_factor_bank_ne hi _ (Option.some.inj h),
    fun h => region_factor_bank_ne hi _ (Option.some.inj h),
    fun h => region_factor_bank_ne hi _ (Option.some.inj h),
    oracle.preserves_rename_of_forall_ne _ _ (region_factor_bank_ne hi),
    fun h => hb (Option.some.inj h), hs⟩

private def RegionTableRegs {r : ℕ} (W d q μ phi ν : ℕ) (x : Data (r + 16)) : Prop :=
  x.regs wordSize = W ∧ x.regs alphabet = q ∧ x.regs bitCount = 2 ^ μ * q ∧
    x.regs block = ν ∧ x.regs dest = phi + ν * tableWords W (2 ^ μ * q) ∧
    x.regs one = 1 ∧ x.regs zero = 0 ∧ x.regs degree = d ∧
    x.regs wordCount = tableWords W (2 ^ μ * q)

private theorem region_factor_table_exec {r W d q μ phi scratch scratchWords evalCost : ℕ}
    {Φ : Fin d → Bits (2 ^ μ * q)} {oracle : Code Basis.standard r}
    {slots : RegionFactorOracleRegs r} {invariant : Data r → Prop}
    (h : RegionFactorSpec W d q μ phi scratch scratchWords evalCost Φ oracle slots invariant)
    (ν : Fin d) {x : Data (r + 16)}
    (hr : RegionTableRegs W d q μ phi ν x)
    (hI : invariant (x.comap (regionFactorOracleBank r))) :
    ∃ y, ExecWithin W (regionFactorTable oracle slots) x y (2 ^ μ * q * (evalCost + 16) + 5) ∧
      RegionTableRegs W d q μ phi (ν.val + 1) y ∧ invariant (y.comap (regionFactorOracleBank r)) ∧
      PackedTableAt W y (phi + ν.val * tableWords W (2 ^ μ * q)) (Φ ν) ∧
      ∀ k, OutsideWords scratch scratchWords k →
        OutsideWords (phi + ν.val * tableWords W (2 ^ μ * q)) (WordRAM.pack W (Φ ν)).length k →
          y.mem k = x.mem k := by
  let len := 2 ^ μ * q
  let L := tableWords W len
  let a := phi + ν.val * L
  let bank := regionFactorOracleBank r
  rcases hr with ⟨hw, hq, hlen, hν, ha, h1, h0, hd, hL⟩
  let P (j : ℕ) (y : Data (r + 16)) :=
    RegionBitRegs W q len ν a j y ∧ invariant (y.comap bank) ∧ PackedPrefixAt W y a (Φ ν) j ∧
    ∀ k, OutsideWords scratch scratchWords k → OutsideWords a (WordRAM.pack W (Φ ν)).length k →
      y.mem k = x.mem k
  have hFit : Fits W (a + L) := h.output_end_fits.of_le (factor_table_end_le ν.isLt)
  have hInc : Fits W (ν.val + 1) := h.degree_fits.of_le ν.isLt
  unfold regionFactorTable
  wram_exec
  apply WP.name
  intro start hstart
  have start_index : start.regs index = 0 := by rw [hstart]; rfl
  have start_state : P (start.regs index) start := by
    rw [start_index, hstart]
    refine ⟨⟨hw, hq, hlen, hν, ha, rfl, h1, h0⟩, ?_, ?_, fun _ _ _ => rfl⟩
    · rw [Data.comap_set_of_forall_ne _ _ _ (region_factor_bank_ne (by exact of_decide_eq_true rfl))]
      exact hI
    · intro k hk
      exact False.elim (Nat.not_lt_zero _ hk)
  have hbody (y : Data (r + 16)) (hy : P (y.regs index) y) (hLt : y.regs index < len) :
      ∃ z, ExecWithin W (regionFactorBit oracle slots) y z (evalCost + 14) ∧
        P (y.regs index + 1) z ∧ z.regs index = y.regs index + 1 := by
    obtain ⟨z, he, hz, hIn, hP, hF⟩ := region_factor_bit_exec h ν hy.1 hy.2.1 hLt hy.2.2.1
    exact ⟨z, he, ⟨hz, hIn, hP, fun k hk₁ hk₂ => (hF k hk₁ hk₂).trans (hy.2.2.2 k hk₁ hk₂)⟩,
      hz.2.2.2.2.2.1⟩
  obtain ⟨y, he, hy, -⟩ := ExecWithin.loop_count (body := regionFactorBit oracle slots)
    P (fun _ hp => hp.1.2.2.1) hbody (by rw [start_index]; exact Nat.zero_le _) start_state
  have he' : ExecWithin W (.loop (.lt index bitCount) (regionFactorBit oracle slots)) start y
      (len * (evalCost + 16) + 2) := he.mono (by rw [start_index, Nat.sub_zero])
  have hyD : y.regs degree = d :=
    (he.regs_eq (region_factor_bit_preserves oracle slots _ (by exact of_decide_eq_true rfl)
      (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl))).trans
        (by rw [hstart]; exact hd)
  have hyL : y.regs wordCount = L :=
    (he.regs_eq (region_factor_bit_preserves oracle slots _ (by exact of_decide_eq_true rfl)
      (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl))).trans
        (by rw [hstart]; exact hL)
  rcases hy with ⟨⟨hyW, hyQ, hyLen, hyν, hyA, -, hy1, hy0⟩, hyI, hyP, hyF⟩
  have hyPacked := packed_prefix_at_final h.width_pos hyP
  apply WP.of_execWithin he'
  wram_exec [hyD, hyL, hyν, hyA, hy1, hFit, hInc]
  wram_simp [RegionTableRegs, hyW, hyQ, hyLen, hyν, hyA, hy1, hy0, hyD, hyL]
  refine ⟨?_, ⟨rfl, ?_, rfl⟩, ?_, hyPacked, hyF⟩
  · change 2 + (len * (evalCost + 16) + 2) ≤ len * (evalCost + 16) + 4
    omega
  · change a + L = phi + (ν.val + 1) * L
    rw [Nat.add_one_mul, Nat.add_assoc]
  · rw [Data.comap_set_of_forall_ne _ _ _ (region_factor_bank_ne (i := block) (by exact of_decide_eq_true rfl)),
      Data.comap_set_of_forall_ne _ _ _ (region_factor_bank_ne (i := dest) (by exact of_decide_eq_true rfl))]
    exact hyI

/-- Assemble all word-aligned factor arrays using the supplied evaluator. The step count
holds uniformly in the word size, since each loop counts logical factors or logical bits. -/
theorem region_factors_exec {r W d q μ phi scratch scratchWords evalCost : ℕ}
    {Φ : Fin d → Bits (2 ^ μ * q)} {oracle : Code Basis.standard r}
    {slots : RegionFactorOracleRegs r} {invariant : Data r → Prop} {x : Data (r + 16)}
    (h : RegionFactorSpec W d q μ phi scratch scratchWords evalCost Φ oracle slots invariant)
    (hd : 0 < d) (hDegree : x.regs degree = d) (hAlphabet : x.regs alphabet = q)
    (hWidth : x.regs summaryWidth = μ) (hBase : x.regs base = phi)
    (hI : invariant (x.comap (regionFactorOracleBank r))) :
    ∃ y t, Exec W (regionFactorsCode oracle slots) x y t ∧
      t ≤ d * (2 ^ μ * q) * (evalCost + 40) ∧
      (∀ ν : Fin d, PackedTableAt W y (phi + ν.val * tableWords W (2 ^ μ * q)) (Φ ν)) ∧
      invariant (y.comap (regionFactorOracleBank r)) ∧
      ∀ k, OutsideWords scratch scratchWords k →
        OutsideWords phi (d * tableWords W (2 ^ μ * q)) k → y.mem k = x.mem k := by
  let len := 2 ^ μ * q
  let L := tableWords W len
  let bank := regionFactorOracleBank r
  let P (i : ℕ) (y : Data (r + 16)) :=
    RegionTableRegs W d q μ phi i y ∧ invariant (y.comap bank) ∧
    (∀ ν : Fin d, ν.val < i → PackedTableAt W y (phi + ν.val * L) (Φ ν)) ∧
    ∀ k, OutsideWords scratch scratchWords k → OutsideWords phi (d * L) k → y.mem k = x.mem k
  suffices hx : ∃ y, ExecWithin W (regionFactorsCode oracle slots) x y (d * len * (evalCost + 40)) ∧ P d y by
    obtain ⟨y, ⟨t, ht, he⟩, hy⟩ := hx
    exact ⟨y, t, he, ht, fun ν => hy.2.2.1 ν ν.isLt, hy.2.1, hy.2.2.2⟩
  have len_pos : 0 < len := Nat.mul_pos (by simp) h.alphabet_pos
  have L_le : L ≤ len := by
    unfold L tableWords
    have := Nat.div_le_self (len - 1) W
    omega
  have hPack (ν : Fin d) : (WordRAM.pack W (Φ ν)).length = L :=
    length_pack_eq_table_words h.width_pos len_pos (Φ ν)
  have eS : 1 <<< μ = 2 ^ μ := by simp [Nat.shiftLeft_eq]
  have eLen : (1 <<< μ) * q = len := by rw [eS]
  have hSFit : Fits W (1 <<< μ) := by
    rw [eS]
    exact h.table_bits_fit.of_le (Nat.le_mul_of_pos_right _ h.alphabet_pos)
  have hOne : Fits W 1 := Nat.one_lt_two_pow (Nat.ne_of_gt h.width_pos)
  have hZero : Fits W 0 := hOne.of_le (by decide)
  have hLenFit : Fits W len := h.table_bits_fit
  have hSub := hLenFit.of_le (Nat.sub_le len 1)
  have hDiv := hSub.of_le (Nat.div_le_self (len - 1) W)
  have hLF : Fits W ((len - 1) / W + 1) := hLenFit.of_le L_le
  have hbody (y : Data (r + 16)) (hy : P (y.regs block) y) (hLt : y.regs block < d) :
      ∃ z, ExecWithin W (regionFactorTable oracle slots) y z (len * (evalCost + 16) + 5) ∧
        P (y.regs block + 1) z ∧ z.regs block = y.regs block + 1 := by
    let ν : Fin d := ⟨y.regs block, hLt⟩
    obtain ⟨z, he, hz, hzI, hzP, hzF⟩ := region_factor_table_exec h ν hy.1 hy.2.1
    refine ⟨z, he, ⟨hz, hzI, ?_, ?_⟩, hz.2.2.2.1⟩
    · intro τ hτ
      by_cases heq : τ = ν
      · subst heq
        exact hzP
      · have hlt' : τ.val < ν.val := by
          have hne : τ.val ≠ ν.val := fun eq => heq (Fin.ext eq)
          change τ.val < ν.val + 1 at hτ
          omega
        intro k hk
        have hkL : k < L := by simpa only [hPack] using hk
        have hs : OutsideWords scratch scratchWords (phi + τ.val * L + k) := by
          apply outside_words_of_disjoint (factor_table_disjoint h.separate τ.isLt) hkL
        have ho : OutsideWords (phi + ν.val * L) (WordRAM.pack W (Φ ν)).length (phi + τ.val * L + k) := by
          left
          have hmul := factor_table_end_le (phi := phi) (L := L) hlt'
          omega
        exact (hzF _ hs ho).trans (hy.2.2.1 τ hlt' k hk)
    · intro k hs ho
      have ho' : OutsideWords (phi + ν.val * L) (WordRAM.pack W (Φ ν)).length k := by
        rw [hPack]
        have hle := factor_table_end_le (phi := phi) (L := L) ν.isLt
        unfold OutsideWords at *
        omega
      exact (hzF k hs ho').trans (hy.2.2.2 k hs ho)
  unfold regionFactorsCode
  wram_exec [hDegree, hAlphabet, hWidth, hBase, eLen, hSFit, hLenFit, hOne, hZero, hSub, hDiv, hLF]
  apply WP.name
  intro setup hsetup
  have setup_block : setup.regs block = 0 := by rw [hsetup]; rfl
  have setup_state : P (setup.regs block) setup := by
    rw [setup_block, hsetup]
    refine ⟨⟨rfl, hAlphabet, rfl, rfl, ?_, rfl, rfl, hDegree, rfl⟩, ?_, ?_, fun _ _ _ => rfl⟩
    · simp
    · repeat rw [Data.comap_set_of_forall_ne _ _ _ (region_factor_bank_ne (by exact of_decide_eq_true rfl))]
      exact hI
    · intro ν hν
      exact False.elim (Nat.not_lt_zero _ hν)
  obtain ⟨y, he, hy, -⟩ := ExecWithin.loop_count (body := regionFactorTable oracle slots)
    P (fun _ hp => hp.1.2.2.2.2.2.2.2.1) hbody (by rw [setup_block]; omega) setup_state
  have he' : ExecWithin W (.loop (.lt block degree) (regionFactorTable oracle slots)) setup y
      (d * (len * (evalCost + 16) + 7) + 2) := he.mono (by rw [setup_block, Nat.sub_zero])
  apply WP.of_execWithin he'
  refine ⟨?_, hy⟩
  have hDL : d ≤ d * len := Nat.le_mul_of_pos_right _ len_pos
  have hDL' : 1 ≤ d * len := hd.trans_le hDL
  nlinarith only [hDL, hDL']


end DesignPIR.Lib.TwoServers
