import DesignPIR.Lib.RTreeTime.DirectFinalSummary
import DesignPIR.Lib.RTreeTime.DirectNonrootCompletion
import DesignPIR.Lib.RTreeTime.DirectParentUnit
import DesignPIR.Lib.TreeServers.RecursiveSelectorBanks

/-! Lift a selected terminal word into the parent selector's physical record. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit RAddr SummariesAlt Tables TreeServers

set_option autoImplicit false

/-- The root uses two word registers. A descendant uses an array of letters addressed
through its legacy record register. -/
inductive DirectParentRecordLayout (r : ℕ) where
  | split (low high : Fin r)
  | array (record : Fin r) (base : ℕ)

/-- The native root provider reads its record from registers 56 and 52. -/
def DirectParentRecordLayout.root {r : ℕ} (bank : Fin 67 → Fin r) : DirectParentRecordLayout r :=
  .split (bank 56) (bank 52)

/-- The native descendant provider reads its array base from its record register. -/
def DirectParentRecordLayout.descendant {r header : ℕ} (slots : RecursiveSelectorProviderSlots header r)
    (base : ℕ) : DirectParentRecordLayout r :=
  .array slots.record base

/-- Registers read by the record representation. -/
def DirectParentRecordLayout.UsesRegister {r : ℕ} (layout : DirectParentRecordLayout r) (k : Fin r) : Prop :=
  match layout with
  | .split low high => k = low ∨ k = high
  | .array record _ => k = record

/-- Memory cells read by the record representation. -/
def DirectParentRecordLayout.UsesWord {r : ℕ} (layout : DirectParentRecordLayout r) (width addr : ℕ) : Prop :=
  match layout with
  | .split .. => False
  | .array _ base => base ≤ addr ∧ addr < base + width

/-- The completed record available to a native parent provider. -/
def DirectParentRecordAt {Alphabet : Type} {r width m : ℕ} (W L : ℕ)
    (letter : Alphabet ≃ Fin (2 ^ m)) (z : Fin width → Alphabet)
    (layout : DirectParentRecordLayout r) (x : Data r) : Prop :=
  match layout with
  | .split low high =>
    twoWordValue W (x.regs low) (x.regs high) = (recordCode letter z).val ∧
      Fits W (x.regs low) ∧ Fits W (x.regs high)
  | .array record base =>
    x.regs record = base ∧ Fits W (base + width) ∧ base + width ≤ L ∧
      ∀ i : Fin width, x.mem (base + i.val) = (letter (z i)).val

/-- The array digits have the same numeric interpretation as the legacy record code. -/
theorem DirectParentRecordAt.array_digit {Alphabet : Type} {r W L width m base : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin width → Alphabet} {record : Fin r} {x : Data r}
    (hx : DirectParentRecordAt W L letter z (.array record base) x) {i : ℕ} (hi : i < width) :
    x.mem (base + i) = recordDigit (recordCode letter z).val m i :=
  (hx.2.2.2 ⟨i, hi⟩).trans (record_digit_code letter z ⟨i, hi⟩).symm

/-- Changes to other registers and memory cells preserve the record. -/
theorem DirectParentRecordAt.frame {Alphabet : Type} {r W L width m : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin width → Alphabet}
    {layout : DirectParentRecordLayout r} {x y : Data r}
    (hx : DirectParentRecordAt W L letter z layout x)
    (hRegs : ∀ k, layout.UsesRegister k → y.regs k = x.regs k)
    (hMem : ∀ a, layout.UsesWord width a → y.mem a = x.mem a) :
    DirectParentRecordAt W L letter z layout y := by
  cases layout with
  | split low high =>
    have hlo := hRegs low (Or.inl rfl)
    have hhi := hRegs high (Or.inr rfl)
    simpa only [DirectParentRecordAt, hlo, hhi] using hx
  | array record base =>
    refine ⟨(hRegs record rfl).trans hx.1, hx.2.1, hx.2.2.1, fun i => ?_⟩
    exact (hMem _ ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩).trans (hx.2.2.2 i)

/-- A provider frame preserves the lifted record when its work region is disjoint
from the record array and its code preserves the record registers. -/
theorem DirectParentRecordAt.frameWords {Alphabet : Type} {r W L width m work words : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin width → Alphabet}
    {layout : DirectParentRecordLayout r} {x y : Data r}
    (hx : DirectParentRecordAt W L letter z layout x)
    (hRegs : ∀ k, layout.UsesRegister k → y.regs k = x.regs k)
    (hFrame : FrameWords x y work words)
    (hSeparate : ∀ a, layout.UsesWord width a → OutsideWords work words a) :
    DirectParentRecordAt W L letter z layout y :=
  hx.frame hRegs (fun a ha => hFrame a (hSeparate a ha))

/-- Mask installation, cardinality checking and result lookup keep the record when its
registers are fixed by the parent-unit adapter. -/
theorem DirectParentRecordAt.scratch {Alphabet : Type} {r W L width m : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin width → Alphabet}
    {layout : DirectParentRecordLayout r} {regs : DirectParentUnitOracleRegs r} {x y : Data r}
    (hx : DirectParentRecordAt W L letter z layout x)
    (hLayout : ∀ k, layout.UsesRegister k → regs.Fixed k)
    (hMem : y.mem = x.mem) (hRegs : ∀ k, regs.Fixed k → y.regs k = x.regs k) :
    DirectParentRecordAt W L letter z layout y :=
  hx.frame (fun k hk => hRegs k (hLayout k hk)) (fun a _ => congrFun hMem a)

/-- Interpreter stack writes preserve the lifted record if the stack avoids its array. -/
theorem DirectParentRecordAt.store {Alphabet : Type} {r W L width m stack stackWords p v : ℕ}
    {letter : Alphabet ≃ Fin (2 ^ m)} {z : Fin width → Alphabet}
    {layout : DirectParentRecordLayout r} {x : Data r}
    (hx : DirectParentRecordAt W L letter z layout x)
    (hSeparate : ∀ a, layout.UsesWord width a → OutsideWords stack stackWords a)
    (hp : stack ≤ p) (hEnd : p < stack + stackWords) :
    DirectParentRecordAt W L letter z layout (x.write p v) := by
  refine hx.frame (fun _ _ => rfl) (fun a ha => Data.write_mem_of_ne ?_ v)
  intro he
  have h := hSeparate a ha
  unfold OutsideWords at h
  omega

/-- A completed record exists exactly on compatible inputs. The result extends the
retained shared letters and the entire selected terminal word. -/
structure DirectParentRecordLiftResult {Alphabet : Type} {r width count m : ℕ}
    (W L : ℕ) (letter : Alphabet ≃ Fin (2 ^ m)) (φ : Fin count ↪ Fin width)
    {shared : Finset (Fin width)} (γ : shared → Alphabet) (σ : Fin count → Alphabet)
    (layout : DirectParentRecordLayout r) (flag : Fin r) (x : Data r) : Prop where
  consistent : x.regs flag ≠ 0 ↔ wordConsistent φ γ σ
  record : x.regs flag ≠ 0 → ∃ z : Fin width → Alphabet,
    DirectParentRecordAt W L letter z layout x ∧ (fun i : shared => z i) = γ ∧ z ∘ φ = σ

private theorem full_terminal_mask_fits {W count : ℕ} (hCount : count ≤ W) :
    Fits W (2 ^ count - 1) :=
  (Nat.sub_lt (Nat.two_pow_pos count) (by decide : 0 < 1)).trans_le
    (Nat.pow_le_pow_right two_pos hCount)

private theorem full_terminal_mask_testBit {count : ℕ} (i : Fin count) :
    (2 ^ count - 1).testBit i.val = true := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact i.isLt

/-- Complete the full terminal word at the binary root. The parent provider bank
can place completion slots 8 and 9 at its native low and high record registers. -/
def directRootParentRecordLiftCode {r : ℕ} (jStar : ℕ) (bank : Fin 40 → Fin r) :
    Code Basis.standard r :=
  .seq (.op (.const (bank 33) (2 ^ lagrangeWidth jStar - 1))) (directRootCompleteCode.rename bank)

open private root_binary_record_bit from DesignPIR.Lib.RTreeTime.DirectFinalSummary

/-- Complete the binary root without writing memory. Bank slots 30–32 contain the
terminal position row, cutoff width, and physical width. Slot 34 contains the full
terminal word, slots 35–38 hold the sparse shared assignment, and slot 10 returns
the exact compatibility flag. -/
theorem direct_root_parent_record_lift_execBounded {r W L geom j jStar : ℕ}
    (bank : Fin 40 → Fin r) (hBank : bank.Injective)
    (φ : Fin (lagrangeWidth jStar) ↪ Fin (lagrangeWidth j))
    (shared : Finset (Fin (lagrangeWidth j))) (γ : shared → F2) (σ : Bits (lagrangeWidth jStar))
    {x : Data r} (hW : 0 < W) (hWidth : lagrangeWidth j ≤ 2 * W)
    (hCount : lagrangeWidth jStar ≤ W)
    (hGeom : x.regs (bank 30) = geom) (hCountReg : x.regs (bank 31) = lagrangeWidth jStar)
    (hPhysical : x.regs (bank 32) = W)
    (hDense : x.regs (bank 34) = (recordCode (m := 1) TwoBuild.binaryLetter σ).val)
    (hSharedFit : ∀ i : Fin 4, Fits W (x.regs (bank (![35, 36, 37, 38] i))))
    (hFit : Fits W (geom + lagrangeWidth jStar)) (hBound : geom + lagrangeWidth jStar ≤ L)
    (hPositions : ∀ i : Fin (lagrangeWidth jStar), x.mem (geom + i.val) = (φ i).val)
    (hShared : DirectRootSparseAssignment (Function.Embedding.subtype fun i => i ∈ shared) γ
      (twoWordValue W (x.regs (bank 35)) (x.regs (bank 36)))
      (twoWordValue W (x.regs (bank 37)) (x.regs (bank 38)))) :
    ∃ y, ExecBounded W L (directRootParentRecordLiftCode jStar bank) x y (24 * lagrangeWidth jStar + 43) ∧
      DirectParentRecordLiftResult (m := 1) W L TwoBuild.binaryLetter φ γ σ
        (.split (bank 8) (bank 9)) (bank 10) y ∧ y.mem = x.mem ∧
      (∀ i : Fin 40, 25 ≤ i.val → i.val < 39 → i ≠ 33 → y.regs (bank i) = x.regs (bank i)) ∧
      (∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k) := by
  classical
  let count := lagrangeWidth jStar
  let mask := 2 ^ count - 1
  let a := x.set (bank 33) mask
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const (bank 33) mask)) x a 1 :=
    ExecBounded.const (full_terminal_mask_fits hCount)
  have haReg (i : Fin 40) (hi : i ≠ 33) : a.regs (bank i) = x.regs (bank i) :=
    Data.set_regs_of_ne (fun he => hi (hBank he)) _
  have haDense : (a.comap bank).regs 34 = (recordCode (m := 1) TwoBuild.binaryLetter σ).val :=
    (haReg 34 (by decide)).trans hDense
  have haDenseFit : Fits W ((a.comap bank).regs 34) := by
    rw [haDense]
    exact (recordCode (m := 1) TwoBuild.binaryLetter σ).isLt.trans_le
      (Nat.pow_le_pow_right two_pos (by simpa only [one_mul] using hCount))
  have haSharedFit (i : Fin 4) : Fits W ((a.comap bank).regs (![35, 36, 37, 38] i)) := by
    have hi : (![35, 36, 37, 38] i : Fin 40) ≠ 33 := (by decide : ∀ i : Fin 4,
      (![35, 36, 37, 38] i : Fin 40) ≠ 33) i
    exact (haReg _ hi).symm ▸ hSharedFit i
  have haShared : DirectRootSparseAssignment (Function.Embedding.subtype fun i => i ∈ shared) γ
      (twoWordValue W (a.regs (bank 35)) (a.regs (bank 36)))
      (twoWordValue W (a.regs (bank 37)) (a.regs (bank 38))) := by
    rwa [haReg 35 (by decide), haReg 36 (by decide), haReg 37 (by decide), haReg 38 (by decide)]
  let selected : Finset (Fin count) := univ
  let letters : selected → F2 := fun i => σ i
  have hMask (i : Fin count) : ((a.comap bank).regs 33).testBit i.val = true ↔ i ∈ selected := by
    rw [show (a.comap bank).regs 33 = mask from Data.set_regs_self ..]
    simp [selected, mask, full_terminal_mask_testBit i]
  have hLetters (i : Fin count) : ((a.comap bank).regs 34).testBit i.val = true ↔
      ∃ hi : i ∈ selected, (letters ⟨i, hi⟩).val = 1 := by
    rw [haDense, root_binary_record_bit]
    simp [selected, letters]
  obtain ⟨y, hy, ⟨hyLow, hyHigh, hyFlag, hyRecord, hyMem, hyKeep⟩, hyOuter⟩ :=
    TreeMain.execBounded_rename_post (x := a) hBank
      (direct_root_complete_coordinate_execBounded shared γ selected letters φ (x := a.comap bank)
        hW ((haReg 30 (by decide)).trans hGeom) ((haReg 31 (by decide)).trans hCountReg)
        ((haReg 32 (by decide)).trans hPhysical)
        (show Fits W ((a.comap bank).regs 33) from (show (a.comap bank).regs 33 = mask from Data.set_regs_self ..).symm ▸
          full_terminal_mask_fits hCount)
        haDenseFit haSharedFit hFit hBound hPositions hWidth haShared hMask hLetters)
  refine ⟨y, (ha.seq hy).mono (by dsimp [count]; omega), ⟨?_, ?_⟩, hyMem, ?_, ?_⟩
  · refine hyFlag.trans ⟨?_, ?_⟩
    · intro h i hi
      exact h ⟨i, mem_univ i⟩ hi
    · intro h i hi
      exact h i.val hi
  · intro hFlag
    obtain ⟨z, hz, hzShared, hzTerminal⟩ := hyRecord hFlag
    refine ⟨z, ⟨hz, hyLow, hyHigh⟩, hzShared, ?_⟩
    funext i
    exact congrFun hzTerminal ⟨i, mem_univ i⟩
  · intro i h25 h39 hi
    exact (hyKeep i h25 h39).trans (haReg i hi)
  · intro k hk
    exact (hyOuter k hk).trans (Data.set_regs_of_ne (hk 33).symm _)

/-- Complete the full terminal word for a descendant. Bank slot 0 supplies and retains
the base of the parent record array. -/
def directNonrootParentRecordLiftCode {r : ℕ} (jStar : ℕ) (bank : Fin 20 → Fin r) :
    Code Basis.standard r :=
  .seq (.op (.const (bank 7) (2 ^ lagrangeWidth jStar - 1))) (directNonrootCompletionCode.rename bank)

/-- Lift the packed selected factor and the compact shared letters into a descendant
record array. The established record register can be used as the native provider's
array-base input. The lift modifies only that array and its register bank. -/
theorem direct_nonroot_parent_record_lift_execBounded {Alphabet : Type} {r W L base geom j jStar m : ℕ}
    (bank : Fin 20 → Fin r) (hBank : bank.Injective) (letter : Alphabet ≃ Fin (2 ^ m))
    (φ : Fin (lagrangeWidth jStar) ↪ Fin (lagrangeWidth j))
    (shared : Finset (Fin (lagrangeWidth j))) (γ : shared → Alphabet)
    (σ : Fin (lagrangeWidth jStar) → Alphabet) {x : Data r}
    (call : DirectNonrootCompletionAt W L base (lagrangeWidth j) m (recordPositionMask shared)
      (packedSharedCode letter shared γ).val geom (lagrangeWidth jStar) (2 ^ lagrangeWidth jStar - 1)
      (recordCode letter σ).val φ ((x.comap bank).set 7 (2 ^ lagrangeWidth jStar - 1))) :
    ∃ y, ExecBounded W L (directNonrootParentRecordLiftCode jStar bank) x y
        (directNonrootCompletionTime (lagrangeWidth j) (lagrangeWidth jStar) + 1) ∧
      DirectParentRecordLiftResult W L letter φ γ σ (.array (bank 0) base) (bank 9) y ∧
      FrameWords x y base (lagrangeWidth j) ∧
      (∀ i : Fin 20, i.val < 9 → i ≠ 7 → y.regs (bank i) = x.regs (bank i)) ∧
      (∀ k, (∀ i, bank i ≠ k) → y.regs k = x.regs k) := by
  let mask := 2 ^ lagrangeWidth jStar - 1
  let a := x.set (bank 7) mask
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const (bank 7) mask)) x a 1 :=
    ExecBounded.const call.selected_fit
  have hc : a.comap bank = (x.comap bank).set 7 mask := Data.comap_set hBank ..
  obtain ⟨y, hy, ⟨hyFlag, hyRecord, hyFrame, hyKeep⟩, hyOuter⟩ :=
    TreeMain.execBounded_rename_post (x := a) hBank
      (direct_nonroot_full_completion_execBounded letter φ shared γ σ (hc.symm ▸ call))
  have hyBase : y.regs (bank 0) = base := (hyKeep 0 (by decide)).trans
    (show (a.comap bank).regs 0 = base from hc.symm ▸ call.base_reg)
  refine ⟨y, (ha.seq hy).mono (by omega), ⟨hyFlag, ?_⟩, hyFrame, ?_, ?_⟩
  · intro hFlag
    obtain ⟨z, hzShared, hzTerminal, hzArray⟩ := hyRecord hFlag
    exact ⟨z, ⟨hyBase, call.record_fit, call.record_bound, hzArray⟩, hzShared, hzTerminal⟩
  · intro i hi h7
    exact (hyKeep i hi).trans (Data.set_regs_of_ne (fun he => h7 (hBank he)) _)
  · intro k hk
    exact (hyOuter k hk).trans (Data.set_regs_of_ne (hk 7).symm _)

end DesignPIR.Lib.RTreeTime
