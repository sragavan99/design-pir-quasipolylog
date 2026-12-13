import DesignPIR.Lib.SummariesAlt.BoundedArrayCopy
import DesignPIR.Lib.TreeServers.AnswerInputBlocks
import DesignPIR.Lib.TreeServers.AnswerScratchSlices
import DesignPIR.Lib.TreeServers.CanonicalDecodingWeights
import DesignPIR.Lib.TreeServers.DecodingWeightInputs
import DesignPIR.Lib.TreeServers.RecursiveSelectorBanks
import DesignPIR.Lib.TreeServers.RecursiveSelectorRows

/-! Retain a selector row for each ancestor, then gather the canonical leaf weight. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM RamKit SummariesAlt Tables TreeBuild TreeClient TreeMain

set_option autoImplicit false

private def decodingRowCopySources {r : ℕ} (bank : Fin 11 → Fin r)
    (row length : Fin r) : Fin 3 → Fin r :=
  ![row, bank 3, length]

private def decodingRowCopyTargets {r : ℕ} (copier : Fin 7 → Fin r) : Fin 3 → Fin r :=
  copier ∘ Fin.castAdd 4

/-- Save a provider row in the decoding allocation before the next provider call
reuses its own workspace. The pointer-table callback receives the saved row base
in slot 7 and the advanced frontier in slot 3. -/
def retainDecodingWeightRowCode {r : ℕ} (bank : Fin 11 → Fin r) (copier : Fin 7 → Fin r)
    (row length : Fin r) : Code Basis.standard r :=
  .seq (copyBank (decodingRowCopySources bank row length) (decodingRowCopyTargets copier) (copier 6)) <|
  .seq (ArrayCopy.program.rename copier) <|
  .seq (.op (.copy (bank 7) (bank 3))) (.op (.bin .add (bank 3) (bank 3) (copier ArrayCopy.len)))

/-- Retaining a row writes only its destination interval and preserves the loop state. -/
theorem retain_decoding_weight_row_execBounded {r W L N src dest : ℕ} {x : Data r}
    (bank : Fin 11 → Fin r) (copier : Fin 7 → Fin r) (row length : Fin r)
    (hBank : bank.Injective) (hCopy : copier.Injective) (hSep : ∀ i k, copier i ≠ bank k)
    (hRowSep : ∀ i, copier i ≠ row) (hLengthSep : ∀ i, copier i ≠ length)
    (bits : Bits N) (hW : 0 < W) (hRow : x.regs row = src) (hLen : x.regs length = N)
    (hDest : x.regs (bank 3) = dest) (hSrcFit : Fits W (src + N)) (hSrcBelow : src + N ≤ L)
    (hDestFit : Fits W (dest + N)) (hDestBelow : dest + N ≤ L)
    (hDisjoint : dest + N ≤ src) (hBits : BitsAt src x.mem bits) :
    ∃ y, ExecBounded W L (retainDecodingWeightRowCode bank copier row length) x y (7 * N + 10) ∧
      y.regs (bank 7) = dest ∧ y.regs (bank 3) = dest + N ∧ BitsAt dest y.mem bits ∧
      FrameWords x y dest N ∧
      (∀ k, TerminalQueryRowLoopRegister k → y.regs (bank k) = x.regs (bank k)) ∧
      (∀ k, k ≠ bank 3 → k ≠ bank 7 → (∀ i, copier i ≠ k) → y.regs k = x.regs k) := by
  have hTargets : (decodingRowCopyTargets copier).Injective :=
    hCopy.comp (Fin.castAdd_injective 3 4)
  have hArgs : ∀ i k, decodingRowCopySources bank row length i ≠ decodingRowCopyTargets copier k := by
    intro i k
    fin_cases i
    · exact (hRowSep _).symm
    · exact (hSep _ 3).symm
    · exact (hLengthSep _).symm
  obtain ⟨a, ha, haMem, haArgs, haRegs⟩ := copyBank_execBounded
    (B := Basis.standard) (decodingRowCopySources bank row length) (decodingRowCopyTargets copier) (copier 6)
    hTargets hArgs W L x
  have haSrc : (a.comap copier).regs ArrayCopy.src = src := (haArgs 0).trans hRow
  have haDst : (a.comap copier).regs ArrayCopy.dst = dest := (haArgs 1).trans hDest
  have haLen : (a.comap copier).regs ArrayCopy.len = N := (haArgs 2).trans hLen
  have hCopyExec := ArrayCopy.exec_of_separated_or_eq_bounded (L := L) (a.comap copier)
    (fits_one hW.ne') (by rwa [haSrc, haLen]) (by rwa [haDst, haLen])
    (by rw [haDst, haSrc, haLen]; exact Or.inr (Or.inl hDisjoint))
    (by rwa [haSrc, haLen]) (by rwa [haDst, haLen])
  rw [haSrc, haDst, haLen] at hCopyExec
  obtain ⟨b, hb, ⟨hbMem, _, _, hbLen⟩, hbRegs⟩ :=
    TreeMain.execBounded_rename_post (x := a) hCopy hCopyExec
  have hbDest : b.regs (bank 3) = dest :=
    (hbRegs (bank 3) (fun i => hSep i 3)).trans ((haRegs (bank 3) (fun i => hSep _ 3)).trans hDest)
  let c := b.set (bank 7) (b.regs (bank 3))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy (bank 7) (bank 3))) b c 1 :=
    ExecBounded.copy
  have hcDest : c.regs (bank 3) = dest :=
    (Data.set_regs_of_ne (fun he => (by decide : (3 : Fin 11) ≠ 7) (hBank he)) _).trans hbDest
  have hcLen : c.regs (copier ArrayCopy.len) = N := (Data.set_regs_of_ne (hSep _ 7) _).trans hbLen
  let y := c.set (bank 3) (dest + N)
  have hy : ExecBounded (B := Basis.standard) W L
      (.op (.bin .add (bank 3) (bank 3) (copier ArrayCopy.len))) c y 1 := by
    simpa only [y, hcDest, hcLen, BinOp.eval] using
      (ExecBounded.bin (L := L) (x := c) (d := bank 3) (f := BinOp.add)
        (i := bank 3) (j := copier ArrayCopy.len) (by simpa only [hcDest, hcLen, BinOp.eval] using hDestFit))
  have hyRegs (k : Fin r) (hk₃ : k ≠ bank 3) (hk₇ : k ≠ bank 7) (hkCopy : ∀ i, copier i ≠ k) :
      y.regs k = x.regs k := by
    rw [show y.regs k = c.regs k from Data.set_regs_of_ne hk₃ _,
      show c.regs k = b.regs k from Data.set_regs_of_ne hk₇ _, hbRegs k hkCopy, haRegs k (fun i => hkCopy _)]
  have hyMem : y.mem = ArrayCopy.copyPrefix x.mem src dest N := by
    change b.mem = _
    exact hbMem.trans (congrArg (fun mem => ArrayCopy.copyPrefix mem src dest N) haMem)
  refine ⟨y, (ha.seq (hb.seq (hc.seq hy))).mono (by omega), ?_, Data.set_regs_self .., ?_, ?_, ?_, hyRegs⟩
  · exact (Data.set_regs_of_ne (fun he => (by decide : (7 : Fin 11) ≠ 3) (hBank he)) _).trans
      ((Data.set_regs_self ..).trans hbDest)
  · intro i
    rw [hyMem, ArrayCopy.copyPrefix_read i.isLt]
    exact hBits i
  · intro k hk
    rw [hyMem]
    apply ArrayCopy.copyPrefix_outside
    unfold OutsideWords at hk
    omega
  · intro k hk
    have hThree : k ≠ 3 := (by decide : ∀ i : Fin 11, TerminalQueryRowLoopRegister i → i ≠ 3) k hk
    have hSeven : k ≠ 7 := (by decide : ∀ i : Fin 11, TerminalQueryRowLoopRegister i → i ≠ 7) k hk
    exact hyRegs _ (fun he => hThree (hBank he)) (fun he => hSeven (hBank he)) (fun i => hSep i k)

/-- The shared seven-word provider header is copied in stage, cutoff modulus,
cutoff degree, scratch base, slice width, component layout and modulus-base order. -/
def decodingWeightProviderRegs (depth : ℕ) : SelectorTableProviderRegs (recursiveSelectorRegisters 7 depth) :=
  let slots := recursiveSelectorProviderSlots 7 depth
  ⟨slots.mask, slots.record, slots.row⟩

/-- Run one exact stage provider and retain its row in the decoding allocation. -/
def decodingWeightStageCode {r : ℕ} (depth : ℕ) (header : Fin 7 → Fin r)
    (providerBank : Fin (recursiveSelectorRegisters 7 depth) → Fin r)
    (bank : Fin 11 → Fin r) (copier : Fin 7 → Fin r) (length : Fin r)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 depth)) : Code Basis.standard r :=
  let slots := recursiveSelectorProviderSlots 7 depth
  .seq (copyBank header (providerBank ∘ slots.global) (providerBank slots.row)) <|
  .seq (provider.rename providerBank) (retainDecodingWeightRowCode bank copier (providerBank slots.row) length)

set_option maxHeartbeats 800000 in
/-- Take the actual stage provider as an exact-row hypothesis. The returned row
lies above the decoding copy, so later provider calls may reuse their workspace. -/
theorem decoding_weight_stage_execBounded {DB Alphabet X I O : Type}
    [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {r W L depth D e k j N m time providerBase providerWords : ℕ} {x : Data r}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : MaskCoordinate X e k ≃ Fin N) (letter : Alphabet ≃ Fin (2 ^ m))
    (mask : Finset (Fin (lagrangeWidth j))) (hMaskValid : mask ∈ lagrangeQueryDictionary j)
    (record : Fin (lagrangeWidth j) → Alphabet)
    (header : Fin 7 → Fin r) (providerBank : Fin (recursiveSelectorRegisters 7 depth) → Fin r)
    (bank : Fin 11 → Fin r) (copier : Fin 7 → Fin r) (length : Fin r)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 depth))
    (ready : Data (recursiveSelectorRegisters 7 depth) → Prop)
    (hBank : bank.Injective) (hProviderBank : providerBank.Injective) (hCopy : copier.Injective)
    (hHeaderSep : ∀ i k, header i ≠ providerBank ((recursiveSelectorProviderSlots 7 depth).global k))
    (hProviderSep : ∀ i k, providerBank i ≠ bank k) (hCopySep : ∀ i k, copier i ≠ bank k)
    (hCopyProvider : ∀ i k, copier i ≠ providerBank k)
    (hProviderLength : ∀ i, providerBank i ≠ length) (hCopyLength : ∀ i, copier i ≠ length)
    (hAlg : ExactSelectorTableProvider (W := W) (L := L) (cost := time) (base := providerBase) (span := providerWords)
      task hD diamond κ coord letter (decodingWeightProviderRegs depth) provider ready)
    (hReady : ∀ a : Data r, a.mem = x.mem →
      (∀ i, a.regs (providerBank ((recursiveSelectorProviderSlots 7 depth).global i)) = x.regs (header i)) →
      (∀ q, (∀ i, providerBank ((recursiveSelectorProviderSlots 7 depth).global i) ≠ q) → a.regs q = x.regs q) →
      ready (a.comap providerBank))
    (hMask : x.regs (providerBank (decodingWeightProviderRegs depth).mask) = entryMask mask)
    (hRecord : x.regs (providerBank (decodingWeightProviderRegs depth).record) = (recordCode letter record).val)
    (hW : 0 < W) (hLength : x.regs length = N)
    (hDestFit : Fits W (x.regs (bank 3) + N)) (hDestBelow : x.regs (bank 3) + N ≤ L)
    (hSeparate : x.regs (bank 3) + N ≤ providerBase) :
    ∃ y, ExecBounded W L (decodingWeightStageCode depth header providerBank bank copier length provider) x y
        (8 + (time + (7 * N + 10))) ∧
      y.regs (bank 7) = x.regs (bank 3) ∧ y.regs (bank 3) = x.regs (bank 3) + N ∧
      BitsAt (x.regs (bank 3)) y.mem
        (maskedTableCoefficientRow task hD diamond κ coord ⟨⟨mask, hMaskValid⟩, fun p => record p⟩) ∧
      (∀ addr, OutsideWords (x.regs (bank 3)) N addr → OutsideWords providerBase providerWords addr →
        y.mem addr = x.mem addr) ∧
      (∀ i, TerminalQueryRowLoopRegister i → y.regs (bank i) = x.regs (bank i)) ∧
      (∀ q, q ≠ bank 3 → q ≠ bank 7 → (∀ i, providerBank i ≠ q) → (∀ i, copier i ≠ q) →
        y.regs q = x.regs q) := by
  let slots := recursiveSelectorProviderSlots 7 depth
  let regs := decodingWeightProviderRegs depth
  let dst := providerBank ∘ slots.global
  obtain ⟨a, ha, haMem, haHeader, haRegs⟩ :=
    copyBank_execBounded (B := Basis.standard) header dst (providerBank slots.row)
      (hProviderBank.comp slots.global_injective) hHeaderSep W L x
  have haMask : (a.comap providerBank).regs regs.mask = entryMask mask :=
    (haRegs _ (fun i he => slots.global_ne_mask i (hProviderBank he))).trans hMask
  have haRecord : (a.comap providerBank).regs regs.record = (recordCode letter record).val :=
    (haRegs _ (fun i he => slots.global_ne_record i (hProviderBank he))).trans hRecord
  obtain ⟨b, hb, ⟨_, hbMem, hbFit, hbBelow, hbBits, hbRow⟩, hbRegs⟩ :=
    TreeMain.execBounded_rename_post (x := a) hProviderBank
      (hAlg (a.comap providerBank) mask hMaskValid record (hReady a haMem haHeader haRegs) haMask haRecord)
  have hbKeep (q : Fin r) (hq : ∀ i, providerBank i ≠ q) : b.regs q = x.regs q :=
    (hbRegs q hq).trans (haRegs q (fun i => hq (slots.global i)))
  have hbDest := hbKeep (bank 3) (fun i => hProviderSep i 3)
  have hbLength := (hbKeep length hProviderLength).trans hLength
  obtain ⟨y, hy, hyBase, hyFrontier, hyBits, hyMem, hyLoop, hyRegs⟩ :=
    retain_decoding_weight_row_execBounded bank copier (providerBank slots.row) length hBank hCopy hCopySep
      (fun i => hCopyProvider i slots.row) hCopyLength _ hW rfl hbLength hbDest hbFit hbBelow
      hDestFit hDestBelow (hSeparate.trans hbRow) hbBits
  refine ⟨y, ha.seq (hb.seq hy), hyBase, hyFrontier, hyBits, ?_, ?_, ?_⟩
  · intro addr hd hp
    exact (hyMem addr hd).trans ((hbMem addr hp).trans (congrFun haMem addr))
  · intro i hi
    exact (hyLoop i hi).trans (hbKeep _ (fun k => hProviderSep k i))
  · intro q hThree hSeven hProvider hCopier
    exact (hyRegs q hThree hSeven hCopier).trans (hbKeep q hProvider)

private def decodingWeightStageCases {r : ℕ} (index scratch : Fin r) :
    ℕ → List (Code Basis.standard r) → Code Basis.standard r
  | _, [] => .op (.copy index index)
  | first, body :: rest =>
    .seq (.op (.const scratch first))
      (.branch (.eq index scratch) body (decodingWeightStageCases index scratch (first + 1) rest))

/-- Use the loop's stage ordinal to select the compiled provider at that depth.
Slot 9 is available until the loop commits the pointer. -/
def decodingWeightStageDispatchCode {r count : ℕ} (bank : Fin 11 → Fin r)
    (stages : Fin count → Code Basis.standard r) : Code Basis.standard r :=
  decodingWeightStageCases (bank 5) (bank 9) 0 (List.ofFn stages)

private theorem decoding_weight_stage_cases_execBounded {r W L T : ℕ} (index scratch : Fin r)
    (hSep : index ≠ scratch) (stages : List (Code Basis.standard r)) {first ordinal : ℕ}
    (hOrdinal : ordinal < stages.length) (hFit : Fits W (first + ordinal))
    {x : Data r} (hIndex : x.regs index = first + ordinal) (post : Data r → Prop)
    (hStage : ∀ a : Data r, a.mem = x.mem → a.regs scratch = first + ordinal →
      (∀ k, k ≠ scratch → a.regs k = x.regs k) →
      ∃ y, ExecBounded W L stages[ordinal] a y T ∧ post y) :
    ∃ y, ExecBounded W L (decodingWeightStageCases index scratch first stages) x y
        (3 * ordinal + 2 + T) ∧ post y := by
  induction stages generalizing first ordinal x with
  | nil => simp at hOrdinal
  | cons body rest ih =>
    let a := x.set scratch first
    have ha : ExecBounded (B := Basis.standard) W L (.op (.const scratch first)) x a 1 :=
      ExecBounded.const (hFit.of_le (Nat.le_add_right ..))
    have haRegs (k : Fin r) (hk : k ≠ scratch) : a.regs k = x.regs k := Data.set_regs_of_ne hk _
    have haIndex := (haRegs index hSep).trans hIndex
    have haScratch : a.regs scratch = first := Data.set_regs_self ..
    cases ordinal with
    | zero =>
      have he : first + 0 = first := Nat.add_zero _
      obtain ⟨y, hy, hyPost⟩ := hStage a rfl (haScratch.trans he.symm) haRegs
      have ht : (Cond.eq index scratch).Holds a := Cond.holds_eq.mpr (haIndex.trans (he.trans haScratch.symm))
      exact ⟨y, (ha.seq (hy.branch_pos ht)).mono (by omega), hyPost⟩
    | succ ordinal =>
      have hNext : first + ordinal.succ = first + 1 + ordinal := by omega
      have ht : ¬(Cond.eq index scratch).Holds a := by
        rw [Cond.holds_eq, haIndex, haScratch]
        omega
      have hTail : ordinal < rest.length := Nat.lt_of_succ_lt_succ hOrdinal
      obtain ⟨y, hy, hyPost⟩ := ih hTail (hNext ▸ hFit) (haIndex.trans hNext)
        (fun b hbMem hbScratch hbRegs => hStage b hbMem (hbScratch.trans hNext.symm)
          (fun k hk => (hbRegs k hk).trans (haRegs k hk)))
      exact ⟨y, (ha.seq (hy.branch_neg ht)).mono (by omega), hyPost⟩

/-- Per-depth row calls may load their own canonical record and length. Their
bounded proofs combine into the uniform ordered sweep without changing its frame. -/
theorem decoding_weight_stage_dispatch_callback
    {r W L count T left initialFrontier rowBudget : ℕ} (bank : Fin 11 → Fin r) (hBank : bank.Injective)
    (stages : Fin count → Code Basis.standard r) (hCount : Fits W count)
    (protectedReg : Fin r → Prop) (hProtected : ∀ i, ¬protectedReg (bank i))
    (protectedAddr : ℕ → Prop) (reference : Data r) {rowLength : Fin count → ℕ}
    (coefficients : (stage : Fin count) → Bits (rowLength stage))
    (hStage : ∀ (a : Data r) (stage : Fin count),
      a.regs (bank 5) = stage.val → a.regs (bank 6) = 0 →
      initialFrontier ≤ a.regs (bank 3) → a.regs (bank 3) ≤ initialFrontier + stage.val * rowBudget →
      (∀ addr, addr < left ∨ protectedAddr addr → a.mem addr = reference.mem addr) →
      (∀ i, protectedReg i → a.regs i = reference.regs i) →
      ∃ b, ExecBounded W L (stages stage) a b T ∧
        a.regs (bank 3) ≤ b.regs (bank 7) ∧ b.regs (bank 7) + rowLength stage ≤ b.regs (bank 3) ∧
        b.regs (bank 3) ≤ initialFrontier + (stage.val + 1) * rowBudget ∧
        BitsAt (b.regs (bank 7)) b.mem (coefficients stage) ∧
        (∀ addr, addr < a.regs (bank 3) ∨ protectedAddr addr → b.mem addr = a.mem addr) ∧
        (∀ i, TerminalQueryRowLoopRegister i → b.regs (bank i) = a.regs (bank i)) ∧
        ∀ i, protectedReg i → b.regs i = a.regs i) :
    TerminalQuerySizedRowCallbackFramed (W := W) (L := L) (d := count) (μ := 1) bank
      (decodingWeightStageDispatchCode bank stages) (3 * count + T) left initialFrontier rowBudget
      protectedReg protectedAddr reference (rowLength := fun i _ => rowLength i) (fun i _ => coefficients i) := by
  intro a stage bit
  dsimp only
  intro hIndex hBit hLow hHigh hMem hRegs
  have hBitZero : bit.val = 0 := by have := bit.isLt; omega
  have hOrdinal : stage.val * 1 + bit.val = stage.val := by rw [Nat.mul_one, hBitZero, Nat.add_zero]
  rw [hOrdinal] at hHigh ⊢
  let post (b : Data r) : Prop :=
    a.regs (bank 3) ≤ b.regs (bank 7) ∧ b.regs (bank 7) + rowLength stage ≤ b.regs (bank 3) ∧
    b.regs (bank 3) ≤ initialFrontier + (stage.val + 1) * rowBudget ∧
    BitsAt (b.regs (bank 7)) b.mem (coefficients stage) ∧
    (∀ addr, addr < a.regs (bank 3) ∨ protectedAddr addr → b.mem addr = a.mem addr) ∧
    (∀ i, TerminalQueryRowLoopRegister i → b.regs (bank i) = a.regs (bank i)) ∧
    ∀ i, protectedReg i → b.regs i = a.regs i
  have hBankNine (i : Fin 11) (hi : i ≠ 9) : bank i ≠ bank 9 := fun he => hi (hBank he)
  obtain ⟨y, hy, hyPost⟩ := decoding_weight_stage_cases_execBounded (bank 5) (bank 9)
    (hBankNine 5 (by decide)) (List.ofFn stages) (first := 0) (ordinal := stage.val)
    (by simpa only [List.length_ofFn] using stage.isLt) (by simpa using hCount.of_le stage.isLt.le)
    (by rwa [Nat.zero_add]) post (T := T) (fun b hbMem _ hbRegs => by
      have hbFrontier := hbRegs (bank 3) (hBankNine 3 (by decide))
      have hbProtected (i : Fin r) (hi : protectedReg i) : b.regs i = a.regs i :=
        hbRegs i (fun he => hProtected 9 (he ▸ hi))
      obtain ⟨c, hc, hcLow, hcEnd, hcHigh, hcBits, hcMem, hcLoop, hcRegs⟩ := hStage b stage
        ((hbRegs (bank 5) (hBankNine 5 (by decide))).trans hIndex)
        ((hbRegs (bank 6) (hBankNine 6 (by decide))).trans (hBit.trans hBitZero))
        (hbFrontier.symm ▸ hLow) (hbFrontier.symm ▸ hHigh)
        (fun addr ha => (congrFun hbMem addr).trans (hMem addr ha))
        (fun i hi => (hbProtected i hi).trans (hRegs i hi))
      refine ⟨c, ?_, hbFrontier ▸ hcLow, hcEnd, hcHigh, hcBits, ?_, ?_, ?_⟩
      · simpa only [List.getElem_ofFn] using hc
      · intro addr ha
        exact (hcMem addr (hbFrontier.symm ▸ ha)).trans (congrFun hbMem addr)
      · intro i hi
        have hNe := (by decide : ∀ k : Fin 11, TerminalQueryRowLoopRegister k → k ≠ 9) i hi
        exact (hcLoop i hi).trans (hbRegs _ (hBankNine i hNe))
      · intro i hi
        exact (hcRegs i hi).trans (hbProtected i hi))
  exact ⟨y, hy.mono (by have := stage.isLt; omega), hyPost⟩

/-- Construct the stage pointer table, gather its exact coefficients in a separate
bank, and copy their product to the caller's chosen weight register. -/
def canonicalDecodingWeightPreparationCode {r : ℕ} (level : ℕ)
    (bank : Fin 11 → Fin r) (gather : Fin 7 → Fin r) (digits result : Fin r)
    (emit : Code Basis.standard r) : Code Basis.standard r :=
  .seq (terminalQueryRowsCode bank emit) <|
  .seq (.op (.copy (gather 0) (bank 2))) <|
  .seq (.op (.copy (gather 1) digits)) <|
  .seq ((gatherDecodingWeightCode (level + 1)).rename gather) (.op (.copy result (gather 2)))

/-- The per-stage row cost, pointer stores, product and register transfers. -/
def canonicalDecodingWeightPreparationCost (level rowCost : ℕ) : ℕ :=
  terminalQueryRowsCost (level + 1) 1 rowCost + (7 * (level + 1) + 6)

open Classical in
/-- Run the bounded decoding-weight sweep. The exact stage callbacks provide the
rows, and the framed pointer-table loop keeps both the fold and the summary tuple. -/
theorem canonical_decoding_weight_preparation_execBounded
    {r W L n jStar j level T left right initialFrontier rowBudget limit summaryBase summaryWords : ℕ}
    {cfg : Configuration jStar} {u : TaskAt n (firstTreeStage n) jStar level j}
    (hu : CanonicalTaskAncestry cfg u) (h : jStar < j) (o : u.O) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j h).labels) (s : Finset u.X)
    {fold : Fin 64 → Fin r} {mode : ServerSetupMode} {input : List ℕ}
    {value : ℕ → TwoServers.Contribution (answerLeafLength n jStar level)}
    {i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level)} {x : Data r}
    (hx : LeafScalarFrame (W := W) fold mode input value i x)
    (bank : Fin 11 → Fin r) (gather : Fin 7 → Fin r) (digits result : Fin r)
    (hBank : bank.Injective) (hGather : gather.Injective) (emit : Code Basis.standard r)
    (protectedReg : Fin r → Prop) (hProtected : ∀ j, ¬protectedReg (bank j))
    (hGatherProtected : ∀ j, ¬protectedReg (gather j)) (hResultProtected : ¬protectedReg result)
    (hFold : ∀ j, protectedReg (fold j)) (hDigits : protectedReg digits)
    {rowLength : Fin (level + 1) → ℕ}
    (ordinal : (j : Fin (level + 1)) → Fin (rowLength j))
    (coefficients : (j : Fin (level + 1)) → Bits (rowLength j))
    (hWeights : List.ofFn (fun j => coefficients j (ordinal j)) = canonicalLeafDecodingWeights u h o κ p s)
    (hCallback : TerminalQuerySizedRowCallbackFramed (W := W) (L := L) (d := level + 1) (μ := 1)
      bank emit T left initialFrontier rowBudget protectedReg
      (fun addr => summaryBase ≤ addr ∧ addr < summaryBase + summaryWords) x
      (rowLength := fun j _ => rowLength j) (fun j _ => coefficients j))
    (hW : 0 < W) (hCount : x.regs (bank 0) = level + 1) (hOne : x.regs (bank 1) = 1)
    (hBase : x.regs (bank 2) = left) (hFrontier : x.regs (bank 3) = initialFrontier)
    (hRight : x.regs digits = right)
    (hOrdinals : Block.HoldsList right (List.ofFn fun j : Fin (level + 1) => (ordinal j).val) x.mem)
    (hReadOnly : right + (level + 1) ≤ left) (hDisjoint : left + (level + 1) ≤ initialFrontier)
    (hSpace : initialFrontier + (level + 1) * rowBudget ≤ limit) (hFit : Fits W limit) (hLimit : limit ≤ L)
    (hFoldBefore : answerLeafScratchBase mode W n jStar level ≤ left)
    (hSummaryAfter : limit ≤ summaryBase) :
    ∃ y, ExecBounded W L (canonicalDecodingWeightPreparationCode level bank gather digits result emit) x y
        (canonicalDecodingWeightPreparationCost level T) ∧
      y.regs result = (u.task.decodingCoefficient u.arity_le u.diamond o κ
        (tabulationCoordinate (cfg.stage j h).valid.labels_valid p) s).val ∧
      LeafScalarFrame (W := W) fold mode input value i y ∧
      (∀ addr, addr < left ∨ (summaryBase ≤ addr ∧ addr < summaryBase + summaryWords) → y.mem addr = x.mem addr) ∧
      (∀ k, protectedReg k → y.regs k = x.regs k) := by
  let protectedAddr := fun addr => summaryBase ≤ addr ∧ addr < summaryBase + summaryWords
  have hSep : ∀ addr, protectedAddr addr → addr < left ∨ left + (level + 1) ≤ addr := by
    intro addr ha
    exact Or.inr (hDisjoint.trans ((Nat.le_add_right _ _).trans (hSpace.trans (hSummaryAfter.trans ha.1))))
  obtain ⟨a, ha, ⟨picks, haRows, haWeights⟩, _, _, haMem, haRegs, haInputs⟩ :=
    decoding_weight_inputs_execBounded_framed bank hBank emit protectedReg hProtected protectedAddr hSep
      ordinal coefficients (canonicalLeafDecodingWeights u h o κ p s) hWeights hCallback
      hW hCount hOne hBase hFrontier hOrdinals hReadOnly hDisjoint hSpace hFit hLimit
  let b := a.set (gather 0) (a.regs (bank 2))
  let c := b.set (gather 1) (b.regs digits)
  have hb : ExecBounded (B := Basis.standard) W L (.op (.copy (gather 0) (bank 2))) a b 1 :=
    ExecBounded.copy
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy (gather 1) digits)) b c 1 :=
    ExecBounded.copy
  have hcLeft : (c.comap gather).regs 0 = left :=
    (Data.set_regs_of_ne (fun he => (by decide : (0 : Fin 7) ≠ 1) (hGather he)) _).trans
      ((Data.set_regs_self ..).trans ((haInputs 2 (by decide)).trans hBase))
  have hDigitsSep : ∀ j, digits ≠ gather j := fun j he => hGatherProtected j (he ▸ hDigits)
  have hcRight : (c.comap gather).regs 1 = right :=
    (Data.set_regs_self ..).trans ((Data.set_regs_of_ne (hDigitsSep 0) _).trans ((haRegs _ hDigits).trans hRight))
  obtain ⟨d, hd, ⟨hdWeight, hdMem⟩, hdRegs⟩ := TreeMain.execBounded_rename_post (x := c) hGather
    (canonical_leaf_decoding_weight_execBounded hu h o κ p s picks haWeights hW hcLeft hcRight haRows)
  let y := d.set result (d.regs (gather 2))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy result (gather 2))) d y 1 := ExecBounded.copy
  have hyRegs (k : Fin r) (hk : protectedReg k) : y.regs k = x.regs k := by
    have hSepGather (j : Fin 7) : gather j ≠ k := fun he => hGatherProtected j (he.symm ▸ hk)
    have hSepResult : k ≠ result := fun he => hResultProtected (he ▸ hk)
    rw [show y.regs k = d.regs k from Data.set_regs_of_ne hSepResult _, hdRegs k hSepGather]
    exact (Data.set_regs_of_ne (hSepGather 1).symm _).trans
      ((Data.set_regs_of_ne (hSepGather 0).symm _).trans (haRegs k hk))
  have hyMem (addr : ℕ) (ha : addr < left ∨ protectedAddr addr) : y.mem addr = x.mem addr :=
    (congrFun hdMem addr).trans (haMem addr ha)
  have hyFrame := hx.frame_scratch hW (fun j _ => hyRegs (fold j) (hFold j))
    (fun addr ha => hyMem addr (Or.inl (ha.trans_le hFoldBefore)))
  refine ⟨y, ?_, (Data.set_regs_self ..).trans hdWeight, hyFrame, hyMem, hyRegs⟩
  unfold canonicalDecodingWeightPreparationCode canonicalDecodingWeightPreparationCost
  exact (ha.seq (hb.seq (hc.seq (hd.seq hy)))).mono (by omega)

end DesignPIR.Lib.TreeServers
