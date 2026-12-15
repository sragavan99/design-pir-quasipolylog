import DesignPIR.Lib.TreeServers.CanonicalDecodingWeightPreparation

/-! Retain the exact decoding-weight row from a direct selector provider. -/

namespace DesignPIR.Lib.RTreeTime

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.WordRAM RamKit SummariesAlt Tables TreeBuild TreeClient TreeMain TreeServers

/-- An exact weight provider accepts the caller's representation of the selected mask and record. -/
def DirectWeightStageProvider {DB Alphabet X I O : Type}
    [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {D e k j N r W L cost base span : ℕ}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : MaskCoordinate X e k ≃ Fin N)
    (row : Fin r) (provider : Code Basis.standard r) (ready : Data r → Prop)
    (input : Finset (Fin (lagrangeWidth j)) → (Fin (lagrangeWidth j) → Alphabet) → Data r → Prop) : Prop :=
  ∀ (x : Data r) (mask : Finset (Fin (lagrangeWidth j))) (hMaskValid : mask ∈ lagrangeQueryDictionary j)
    (record : Fin (lagrangeWidth j) → Alphabet), ready x → input mask record x →
    ∃ y, ExecBounded W L provider x y cost ∧ FrameWords x y base span ∧
      Fits W (y.regs row + N) ∧ y.regs row + N ≤ L ∧
      BitsAt (y.regs row) y.mem
        (maskedTableCoefficientRow task hD diamond κ coord ⟨⟨mask, hMaskValid⟩, fun p => record p⟩) ∧
      base ≤ y.regs row

set_option maxHeartbeats 800000 in
/-- Install the seven-word header and retain the exact coefficient row below the provider
workspace. The input predicate can describe either a two-word root or an array of letters. -/
theorem direct_decoding_weight_stage_execBounded {DB Alphabet X I O : Type}
    [Fintype X] [DecidableEq X] [DecidableEq Alphabet]
    {r W L depth D e k j N time providerBase providerWords : ℕ} {x : Data r}
    (task : PolynomialSelectorTask DB Alphabet X I O D) (hD : D ≤ lagrangeWidth j)
    (diamond : Alphabet) (κ : I) (coord : MaskCoordinate X e k ≃ Fin N)
    (mask : Finset (Fin (lagrangeWidth j))) (hMaskValid : mask ∈ lagrangeQueryDictionary j)
    (record : Fin (lagrangeWidth j) → Alphabet)
    (header : Fin 7 → Fin r) (providerBank : Fin (recursiveSelectorRegisters 7 depth) → Fin r)
    (bank : Fin 11 → Fin r) (copier : Fin 7 → Fin r) (length : Fin r)
    (provider : Code Basis.standard (recursiveSelectorRegisters 7 depth))
    (ready : Data (recursiveSelectorRegisters 7 depth) → Prop)
    (input : Finset (Fin (lagrangeWidth j)) → (Fin (lagrangeWidth j) → Alphabet) →
      Data (recursiveSelectorRegisters 7 depth) → Prop)
    (hBank : bank.Injective) (hProviderBank : providerBank.Injective) (hCopy : copier.Injective)
    (hHeaderSep : ∀ i k, header i ≠ providerBank ((recursiveSelectorProviderSlots 7 depth).global k))
    (hProviderSep : ∀ i k, providerBank i ≠ bank k) (hCopySep : ∀ i k, copier i ≠ bank k)
    (hCopyProvider : ∀ i k, copier i ≠ providerBank k)
    (hProviderLength : ∀ i, providerBank i ≠ length) (hCopyLength : ∀ i, copier i ≠ length)
    (hAlg : DirectWeightStageProvider (W := W) (L := L) (cost := time) (base := providerBase)
      (span := providerWords) task hD diamond κ coord (decodingWeightProviderRegs depth).row provider ready input)
    (hReady : ∀ a : Data r, a.mem = x.mem →
      (∀ i, a.regs (providerBank ((recursiveSelectorProviderSlots 7 depth).global i)) = x.regs (header i)) →
      (∀ q, (∀ i, providerBank ((recursiveSelectorProviderSlots 7 depth).global i) ≠ q) → a.regs q = x.regs q) →
      ready (a.comap providerBank) ∧ input mask record (a.comap providerBank))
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
  let dst := providerBank ∘ slots.global
  obtain ⟨a, ha, haMem, haHeader, haRegs⟩ :=
    copyBank_execBounded (B := Basis.standard) header dst (providerBank slots.row)
      (hProviderBank.comp slots.global_injective) hHeaderSep W L x
  obtain ⟨haReady, haInput⟩ := hReady a haMem haHeader haRegs
  obtain ⟨b, hb, ⟨hbMem, hbFit, hbBelow, hbBits, hbRow⟩, hbRegs⟩ :=
    TreeMain.execBounded_rename_post (x := a) hProviderBank
      (hAlg (a.comap providerBank) mask hMaskValid record haReady haInput)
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

end DesignPIR.Lib.RTreeTime
