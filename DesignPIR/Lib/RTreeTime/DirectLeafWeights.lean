import DesignPIR.Lib.RTreeTime.DirectSelectorAncestry
import DesignPIR.Lib.RTreeTime.DirectScalarAssembly
import DesignPIR.Lib.TreeServers.CanonicalLeafWeightInit
import DesignPIR.Lib.TreeServers.CanonicalDecodingWeightStages

/-! The direct leaf's decoding-weight sweep and typed coefficient gather. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM Finset RamKit Summaries SummariesAlt
  Tables TreeBuild TreeClient TreeMain TreeServers

open private leafWeightInitDestinations leafWeightAddressesCode leafWeightSweepLocalCode
  leaf_weight_addresses_execBounded leaf_weight_sweep_local_execBounded
  from DesignPIR.Lib.TreeServers.CanonicalLeafWeightInit

open private DirectComponentAncestorsResult.frame_before_moduli
  from DesignPIR.Lib.RTreeTime.DirectComponentGeometry

set_option autoImplicit false

/-- The answer ordinal and selector header are retained while the digit decoder,
stage loop, providers, and final gather use the supplied scratch banks. -/
structure DirectLeafWeightBanks (r : ℕ) where
  header : Fin 7 → Fin r
  answer : Fin r
  digit : Fin 23 → Fin r
  loop : Fin 11 → Fin r
  gather : Fin 7 → Fin r
  copy : Fin 7 → Fin r
  provider (d : ℕ) : Fin (recursiveSelectorRegisters 7 d) → Fin r
  length (d : ℕ) : Fin r

/-- Address of the colex radices, followed by the selected digits. -/
def directLeafWeightRadixBase (H span : ℕ) : ℕ := H + 9 * span

def directLeafWeightDigitBase (H span level : ℕ) : ℕ :=
  directLeafWeightRadixBase H span + 7 * (level + 1)

def directLeafWeightInitSources {r : ℕ} (b : DirectLeafWeightBanks r) : Fin 4 → Fin r :=
  ![b.header 0, b.answer, b.header 3, b.header 4]

private def weightSweepInitBank {r : ℕ} (b : DirectLeafWeightBanks r) : Fin 6 → Fin r :=
  ![b.loop 0, b.loop 1, b.loop 2, b.loop 3, b.digit 12, b.digit 13]

private def shiftWeightBase : Code Basis.standard 23 :=
  .seq (.op (.const 20 5)) <|
  .seq (.op (.bin .mul 20 20 15)) (.op (.bin .add 14 14 20))

/-- Reuse the mixed-radix decoder with digits in slice 9 and row tables in slices 10–11. -/
def directLeafWeightInitCode {r : ℕ} (b : DirectLeafWeightBanks r) (jStar level : ℕ) :
    Code Basis.standard r :=
  .seq (copyBank (directLeafWeightInitSources b) (b.digit ∘ leafWeightInitDestinations) (b.digit 0)) <|
  .seq (shiftWeightBase.rename b.digit) <|
  .seq ((leafWeightAddressesCode (level + 1)).rename b.digit) <|
  .seq ((leafWeightSweepLocalCode (level + 1)).rename (weightSweepInitBank b))
    ((leafWeightDigitsCode jStar (level + 1)).rename b.digit)

/-- Time for shifted addresses and the existing bounded colex digit decoder. -/
def directLeafWeightInitTime (J jStar level : ℕ) : ℕ :=
  canonicalLeafWeightInitTime J jStar level + 3

/-- Shift the output layout while keeping the original selector header. -/
private theorem shift_weight_base_execBounded {W L H span : ℕ} {x : Data 23}
    (hH : x.regs 14 = H) (hSpan : x.regs 15 = span) (hPos : 0 < span)
    (hFit : Fits W (H + 5 * span)) :
    ∃ y, ExecBounded W L shiftWeightBase x y 3 ∧ y.regs 14 = H + 5 * span ∧
      y.regs 15 = x.regs 15 ∧ y.regs 0 = x.regs 0 ∧ y.regs 18 = x.regs 18 ∧ y.mem = x.mem := by
  let a := x.set 20 5
  let b := a.set 20 (5 * span)
  let y := b.set 14 (H + 5 * span)
  have ha20 : a.regs 20 = 5 := Data.set_regs_self ..
  have ha15 : a.regs 15 = span := (Data.set_regs_of_ne (by decide) _).trans hSpan
  have hb14 : b.regs 14 = H := by simpa [a, b, Data.set] using hH
  have hb20 : b.regs 20 = 5 * span := Data.set_regs_self ..
  have hFive : Fits W 5 := hFit.of_le (by omega)
  have ha : ExecBounded (B := Basis.standard) W L (.op (.const 20 5)) x a 1 := ExecBounded.const hFive
  have hb : ExecBounded (B := Basis.standard) W L (.op (.bin .mul 20 20 15)) a b 1 := by
    have he : BinOp.mul.eval (a.regs 20) (a.regs 15) = 5 * span := by simp [BinOp.eval, ha20, ha15]
    simpa only [he] using (ExecBounded.bin (L := L) (x := a) (f := .mul) (d := 20) (i := 20) (j := 15)
      (he.symm ▸ hFit.of_le (Nat.le_add_left ..)))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.bin .add 14 14 20)) b y 1 := by
    have he : BinOp.add.eval (b.regs 14) (b.regs 20) = H + 5 * span := by simp [BinOp.eval, hb14, hb20]
    simpa only [he] using (ExecBounded.bin (L := L) (x := b) (f := .add) (d := 14) (i := 14) (j := 20)
      (he.symm ▸ hFit))
  exact ⟨y, ha.seq (hb.seq hy), Data.set_regs_self .., by simp [a, b, y, Data.set],
    by simp [a, b, y, Data.set], by simp [a, b, y, Data.set], rfl⟩

/-- Installed colex digits, pointer table and initial coefficient frontier. -/
structure DirectLeafWeightInitAt {r : ℕ} (b : DirectLeafWeightBanks r) (J jStar level H span answer : ℕ)
    (x y : Data r) : Prop where
  count : y.regs (b.loop 0) = level + 1
  one : y.regs (b.loop 1) = 1
  base : y.regs (b.loop 2) = H + 10 * span
  frontier : y.regs (b.loop 3) = H + 11 * span
  digitBase : y.regs (b.digit 19) = directLeafWeightDigitBase H span level
  digits : Block.HoldsList (directLeafWeightDigitBase H span level)
    (List.ofFn (answerMonomialDigit J jStar (level + 1) answer)) y.mem
  mem_frame : FrameWords x y (directLeafWeightRadixBase H span) span
  reg_frame : ∀ i, (∀ k, b.digit k ≠ i) → (∀ k, b.loop k ≠ i) → y.regs i = x.regs i

private theorem weight_sweep_init_injective {r : ℕ} (b : DirectLeafWeightBanks r)
    (hDigit : b.digit.Injective) (hLoop : b.loop.Injective)
    (hSep : ∀ i k, b.digit i ≠ b.loop k) : (weightSweepInitBank b).Injective := by
  intro i k h
  fin_cases i <;> fin_cases k
  all_goals first | rfl | exact False.elim (hSep _ _ h) | exact False.elim (hSep _ _ h.symm) |
    exact False.elim ((by decide : ¬ _ = _) (hLoop h)) |
    exact False.elim ((by decide : ¬ _ = _) (hDigit h))

private theorem weight_sweep_init_outside_digit {r : ℕ} (b : DirectLeafWeightBanks r)
    (hDigit : b.digit.Injective) (hSep : ∀ i k, b.digit i ≠ b.loop k)
    (k : Fin 23) (h12 : k ≠ 12) (h13 : k ≠ 13) (i : Fin 6) :
    weightSweepInitBank b i ≠ b.digit k := by
  fin_cases i
  · exact (hSep _ _).symm
  · exact (hSep _ _).symm
  · exact (hSep _ _).symm
  · exact (hSep _ _).symm
  · exact fun he => h12 (hDigit he.symm)
  · exact fun he => h13 (hDigit he.symm)

/-- Initialize the direct sweep from the answer ordinal and the retained header. -/
theorem direct_leaf_weight_init_execBounded {r W L J jStar level H span answer : ℕ}
    (b : DirectLeafWeightBanks r) {x : Data r}
    (hDigit : b.digit.Injective) (hLoop : b.loop.Injective) (hSep : ∀ i k, b.digit i ≠ b.loop k)
    (hSource : ∀ i k, directLeafWeightInitSources b i ≠ b.digit k)
    (hJ : x.regs (b.header 0) = J) (hAnswer : x.regs b.answer = answer)
    (hH : x.regs (b.header 3) = H) (hSpan : x.regs (b.header 4) = span)
    (hStage : (level + 1) * jStar ≤ J) (hSizes : ∀ i < level + 1, MessageDimensionsFit W J jStar i)
    (hRoot : Fits W (2 ^ (J + 1))) (hAnswerBound : answer < outputCount J jStar (level + 1))
    (hRoom : 8 * (level + 1) ≤ span)
    (hFit : Fits W (H + 11 * span)) (hBelow : H + 11 * span ≤ L) :
    ∃ y, ExecBounded W L (directLeafWeightInitCode b jStar level) x y
        (directLeafWeightInitTime J jStar level) ∧
      DirectLeafWeightInitAt b J jStar level H span answer x y := by
  let table := directLeafWeightRadixBase H span
  let dest := directLeafWeightDigitBase H span level
  let count := level + 1
  have hEnd : dest + count ≤ table + span := by unfold dest count directLeafWeightDigitBase; omega
  obtain ⟨a, ha, haMem, haCopy, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (directLeafWeightInitSources b) (b.digit ∘ leafWeightInitDestinations) (b.digit 0)
    (hDigit.comp (by decide)) (fun i k => hSource i _) W L x
  obtain ⟨v, hv, ⟨hvH, hvSpan, hvJ, hvAnswer, hvMem⟩, hvFrame⟩ :=
    execBounded_rename_post (x := a) hDigit
      (shift_weight_base_execBounded (L := L) ((haCopy 2).trans hH) ((haCopy 3).trans hSpan)
        (by omega) (hFit.of_le (by omega)))
  obtain ⟨c, hc, ⟨hcJ, hcAnswer, hcTable, hcDest, hcLeft, hcFrontier, hcMem⟩, hcFrame⟩ :=
    execBounded_rename_post (x := v) hDigit
      (leaf_weight_addresses_execBounded (L := L) (hvJ.trans ((haCopy 0).trans hJ))
        (hvAnswer.trans ((haCopy 1).trans hAnswer)) hvH (hvSpan.trans ((haCopy 3).trans hSpan))
        hRoom (hFit.of_le (by omega)))
  have hCount : Fits W count := hFit.of_le (by dsimp only [count]; omega)
  have hOne : Fits W 1 := hCount.of_le (Nat.le_add_left 1 level)
  obtain ⟨d, hd, ⟨hdCount, hdOne, hdLeft, hdFrontier, hdMem⟩, hdFrame⟩ :=
    execBounded_rename_post (x := c) (weight_sweep_init_injective b hDigit hLoop hSep)
      (leaf_weight_sweep_local_execBounded (L := L) hCount hOne
        (show (c.comap (weightSweepInitBank b)).regs 4 = H + 10 * span from by
          change c.regs (b.digit 12) = _
          exact hcLeft.trans (by omega))
        (show (c.comap (weightSweepInitBank b)).regs 5 = H + 11 * span from by
          change c.regs (b.digit 13) = _
          exact hcFrontier.trans (by omega)))
  have hdDigit (k : Fin 23) (h12 : k ≠ 12) (h13 : k ≠ 13) : d.regs (b.digit k) = c.regs (b.digit k) :=
    hdFrame _ (weight_sweep_init_outside_digit b hDigit hSep k h12 h13)
  have hcTable' : c.regs (b.digit 16) = table := by
    change c.regs (b.digit 16) = _ at hcTable
    unfold canonicalLeafWeightRadixBase at hcTable
    unfold table directLeafWeightRadixBase
    omega
  have hcDest' : c.regs (b.digit 19) = dest := by
    change c.regs (b.digit 19) = _ at hcDest
    unfold canonicalLeafWeightDigitBase canonicalLeafWeightRadixBase at hcDest
    unfold dest directLeafWeightDigitBase directLeafWeightRadixBase
    omega
  have hdigs := leaf_weight_digits_execBounded (L := L) (x := d.comap b.digit) hStage
    ((hdDigit 0 (by decide) (by decide)).trans hcJ)
    ((hdDigit 16 (by decide) (by decide)).trans hcTable')
    ((hdDigit 18 (by decide) (by decide)).trans hcAnswer)
    ((hdDigit 19 (by decide) (by decide)).trans hcDest') hSizes hRoot
    ((hSizes level (by omega)).answer.of_le hAnswerBound.le) hAnswerBound
    (hFit.of_le (by unfold table directLeafWeightRadixBase; omega))
    (by unfold table directLeafWeightRadixBase; omega)
    (hFit.of_le (hEnd.trans (by unfold table directLeafWeightRadixBase; omega)))
    (hEnd.trans (by unfold table directLeafWeightRadixBase; omega)) (Or.inl (Nat.le_refl _))
  obtain ⟨y, hy, ⟨hyBase, hyDigits, hyMem⟩, hyFrame⟩ := execBounded_rename_post (x := d) hDigit hdigs
  have hySweep (k : Fin 11) : y.regs (b.loop k) = d.regs (b.loop k) := hyFrame _ (fun i => hSep i k)
  have hBefore : d.mem = x.mem := hdMem.trans (hcMem.trans (hvMem.trans haMem))
  refine ⟨y, (ha.seq (hv.seq (hc.seq (hd.seq hy)))).mono ?_, ?_⟩
  · unfold directLeafWeightInitTime canonicalLeafWeightInitTime
    omega
  refine ⟨(hySweep 0).trans hdCount, (hySweep 1).trans hdOne, (hySweep 2).trans hdLeft,
    (hySweep 3).trans hdFrontier, hyBase, hyDigits, ?_, ?_⟩
  · intro addr hout
    have hTable : OutsideWords table (7 * count) addr := hout.imp id (fun h => by omega)
    have hDest : OutsideWords dest count addr :=
      hout.imp (fun h => h.trans_le (Nat.le_add_right table _)) (hEnd.trans)
    exact (hyMem addr hTable hDest).trans (congrFun hBefore addr)
  · intro k hDigit hSweep
    have hLocal (i : Fin 6) : weightSweepInitBank b i ≠ k := by
      fin_cases i
      · exact hSweep 0
      · exact hSweep 1
      · exact hSweep 2
      · exact hSweep 3
      · exact hDigit 12
      · exact hDigit 13
    exact (hyFrame k hDigit).trans ((hdFrame k hLocal).trans ((hcFrame k hDigit).trans
      ((hvFrame k hDigit).trans (haFrame k (fun i => hDigit (leafWeightInitDestinations i))))))

/-- The record installed in the selector is the shared assignment completed by
zero letters outside its domain. -/
noncomputable def directLeafWeightRecord {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (e : DecodingWeightStageEntry n J jStar depth cfg) : Fin (lagrangeWidth e.j) → e.task.Alphabet :=
  sharedCompletionRecord e.task.letterCoord ((cfg.stage e.j e.cutoff).labels.path e.pair.1).sharedPositions e.pair.2

/-- Run the per-stage record installation and the checked selector-row retention. -/
def directLeafWeightStageCode {r : ℕ} (b : DirectLeafWeightBanks r) (depth : ℕ)
    (install : Code Basis.standard r) (provider : Code Basis.standard (recursiveSelectorRegisters 7 depth)) :
    Code Basis.standard r :=
  .seq install (decodingWeightStageCode depth b.header (b.provider depth) b.loop b.copy (b.length depth) provider)

/-- The stage may overwrite the loop's row endpoints, its provider bank and its copier. -/
structure DirectLeafWeightStagePlacement {r : ℕ} (b : DirectLeafWeightBanks r) (d : ℕ)
    (keep : Fin r → Prop) : Prop where
  loop : b.loop.Injective
  copy : b.copy.Injective
  provider : (b.provider d).Injective
  header_provider : ∀ i k, b.header i ≠ b.provider d ((recursiveSelectorProviderSlots 7 d).global k)
  provider_loop : ∀ i k, b.provider d i ≠ b.loop k
  copy_loop : ∀ i k, b.copy i ≠ b.loop k
  copy_provider : ∀ i k, b.copy i ≠ b.provider d k
  provider_length : ∀ i, b.provider d i ≠ b.length d
  copy_length : ∀ i, b.copy i ≠ b.length d
  loop_keep : ∀ i, ¬keep (b.loop i)
  provider_keep : ∀ i, ¬keep (b.provider d i)
  copy_keep : ∀ i, ¬keep (b.copy i)

open Classical in
/-- The stage setup supplies the exact typed native mask and record after the
common header copy, and leaves the sweep's retained state available. -/
def DirectLeafWeightStageInstall {r n J jStar depth W L T H span : ℕ} {cfg : Configuration jStar}
    (b : DirectLeafWeightBanks r) (e : DecodingWeightStageEntry n J jStar depth cfg)
    (input : Finset (Fin (lagrangeWidth e.j)) → (Fin (lagrangeWidth e.j) → e.task.Alphabet) →
      Data (recursiveSelectorRegisters 7 depth) → Prop)
    (code : Code Basis.standard r) (keep : Fin r → Prop) (reference : Data r) : Prop :=
  let c := answerTableInQuery (tabulationCoordinate (cfg.stage e.j e.cutoff).valid.labels_valid e.pair)
  ∀ a, (∀ addr < directLeafWeightRadixBase H span, a.mem addr = reference.mem addr) →
    (∀ i, keep i → a.regs i = reference.regs i) →
    ∃ v, ExecBounded W L code a v T ∧ FrameWords a v (H + 12 * span) (4 * span) ∧
      (∀ k, v.regs (b.loop k) = a.regs (b.loop k)) ∧ (∀ i, keep i → v.regs i = a.regs i) ∧
      v.regs (b.length depth) = targetLength J jStar (depth + 1) ∧
      ∀ y : Data r, y.mem = v.mem →
        (∀ i, y.regs (b.provider depth ((recursiveSelectorProviderSlots 7 depth).global i)) = v.regs (b.header i)) →
        (∀ q, (∀ i, b.provider depth ((recursiveSelectorProviderSlots 7 depth).global i) ≠ q) →
          y.regs q = v.regs q) →
        input c.1.val (directLeafWeightRecord e) (y.comap (b.provider depth))

private theorem direct_leaf_weight_row_length {n J jStar depth : ℕ} {cfg : Configuration jStar}
    (e : DecodingWeightStageEntry n J jStar depth cfg) :
    e.rowLength = targetLength J jStar (depth + 1) := by
  change maskLength (targetLength J jStar depth) (selectorDegree jStar depth * lagrangeQueryCap e.j) = _
  rw [targetLength, e.task.stage_eq]

open Classical in
/-- Install one ancestor's native record, run its exact provider, and retain
the required coefficient row at the sweep frontier. -/
theorem direct_leaf_weight_stage_execBounded
    {r W L n J jStar depth H span Tsetup Tprovider : ℕ} {cfg : Configuration jStar}
    (b : DirectLeafWeightBanks r) (e : DecodingWeightStageEntry n J jStar depth cfg)
    (install : Code Basis.standard r) (provider : Code Basis.standard (recursiveSelectorRegisters 7 depth))
    (input : Finset (Fin (lagrangeWidth e.j)) → (Fin (lagrangeWidth e.j) → e.task.Alphabet) →
      Data (recursiveSelectorRegisters 7 depth) → Prop)
    (keep : Fin r → Prop) (place : DirectLeafWeightStagePlacement b depth keep)
    (reference : Data r) {x : Data r}
    (hInstall : DirectLeafWeightStageInstall (W := W) (L := L) (T := Tsetup) (H := H) (span := span)
      b e input install keep reference)
    (hProvider : ∀ v : Data r, (∀ addr < directLeafWeightRadixBase H span, v.mem addr = reference.mem addr) →
      DirectWeightStageProvider (W := W) (L := L) (cost := Tprovider) (base := canonicalSelectorProviderBase H span)
        (span := canonicalSelectorProviderSpan span depth)
        e.task.task e.task.arity_le e.task.diamond e.component e.task.queryCoord (decodingWeightProviderRegs depth).row
        provider (DirectSelectorReady depth J jStar H span v.mem) input)
    (hHeaderKeep : ∀ i, keep (b.header i))
    (hHeader : ∀ i, reference.regs (b.header i) = canonicalSelectorHeaderWords J jStar H span H (H + span) i)
    (hMem : ∀ addr < directLeafWeightRadixBase H span, x.mem addr = reference.mem addr)
    (hKeep : ∀ i, keep i → x.regs i = reference.regs i)
    (hW : 0 < W) (hDest : x.regs (b.loop 3) + e.rowLength ≤ H + 12 * span)
    (hFit : Fits W (H + 12 * span)) (hBelow : H + 12 * span ≤ L) :
    ∃ y, ExecBounded W L (directLeafWeightStageCode b depth install provider) x y
        (Tsetup + (8 + (Tprovider + (7 * e.rowLength + 10)))) ∧
      y.regs (b.loop 7) = x.regs (b.loop 3) ∧ y.regs (b.loop 3) = x.regs (b.loop 3) + e.rowLength ∧
      BitsAt (y.regs (b.loop 7)) y.mem e.coefficients ∧
      (∀ addr < x.regs (b.loop 3), y.mem addr = x.mem addr) ∧
      (∀ i, TerminalQueryRowLoopRegister i → y.regs (b.loop i) = x.regs (b.loop i)) ∧
      ∀ i, keep i → y.regs i = x.regs i := by
  let c := answerTableInQuery (tabulationCoordinate (cfg.stage e.j e.cutoff).valid.labels_valid e.pair)
  let record := directLeafWeightRecord e
  have hLength := direct_leaf_weight_row_length e
  obtain ⟨v, hv, hvFrame, hvLoop, hvKeep, hvLength, hvInput⟩ := hInstall x hMem hKeep
  have hvMem (addr : ℕ) (ha : addr < directLeafWeightRadixBase H span) : v.mem addr = reference.mem addr :=
    (hvFrame addr (Or.inl (ha.trans_le (by unfold directLeafWeightRadixBase; omega)))).trans (hMem addr ha)
  have hvHeader (i : Fin 7) : v.regs (b.header i) =
      canonicalSelectorHeaderWords J jStar H span H (H + span) i :=
    (hvKeep _ (hHeaderKeep i)).trans ((hKeep _ (hHeaderKeep i)).trans (hHeader i))
  have hvDest : v.regs (b.loop 3) + targetLength J jStar (depth + 1) ≤ H + 12 * span := by
    rw [hvLoop, ← hLength]
    exact hDest
  obtain ⟨y, hy, hyBase, hyEnd, hyBits, hyFrame, hyLoop, hyRegs⟩ :=
    direct_decoding_weight_stage_execBounded (x := v) e.task.task e.task.arity_le e.task.diamond e.component
      e.task.queryCoord c.1.val c.1.property record b.header (b.provider depth) b.loop b.copy (b.length depth)
      provider (DirectSelectorReady depth J jStar H span v.mem) input place.loop place.provider place.copy
      place.header_provider place.provider_loop place.copy_loop place.copy_provider place.provider_length place.copy_length
      (hProvider v hvMem)
      (fun a hm hh hr => ⟨⟨fun i => (hh i).trans (hvHeader i), fun addr _ => congrFun hm addr⟩, hvInput a hm hh hr⟩)
      hW hvLength (hFit.of_le hvDest) (hvDest.trans hBelow) (hvDest.trans (by unfold canonicalSelectorProviderBase; omega))
  have hLetters : (fun i : c.1.val => record i) = c.2 :=
    shared_completion_answer_compatible e.task.letterCoord (cfg.stage e.j e.cutoff).valid.labels_valid e.pair
  refine ⟨y, (hv.seq hy).mono (by rw [hLength]), hyBase.trans (hvLoop 3), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hyEnd, hvLoop, hLength]
  · intro i
    have hi := hyBits (Fin.cast hLength i)
    rw [hLetters] at hi
    rw [hyBase]
    exact hi
  · intro addr ha
    have hvAddr : addr < v.regs (b.loop 3) := (hvLoop 3).symm ▸ ha
    have hWork : addr < H + 12 * span := ha.trans_le (Nat.le_add_right .. |>.trans hDest)
    exact (hyFrame addr (Or.inl hvAddr) (Or.inl (hWork.trans_le (by unfold canonicalSelectorProviderBase; omega)))).trans
      (hvFrame addr (Or.inl hWork))
  · exact fun i hi => (hyLoop i hi).trans (hvLoop i)
  · intro i hi
    exact (hyRegs i (fun h => place.loop_keep 3 (h ▸ hi)) (fun h => place.loop_keep 7 (h ▸ hi))
      (fun k h => place.provider_keep k (h ▸ hi)) (fun k h => place.copy_keep k (h ▸ hi))).trans (hvKeep _ hi)

/-- Concrete digit setup, statically dispatched providers, and coefficient gather. -/
def directLeafWeightsCode {r : ℕ} (b : DirectLeafWeightBanks r) (jStar level : ℕ)
    (stages : DirectSelectorStages) (install : Fin (level + 1) → Code Basis.standard r)
    (result : Fin r) : Code Basis.standard r :=
  .seq (directLeafWeightInitCode b jStar level)
    (canonicalDecodingWeightPreparationCode level b.loop b.gather (b.digit 19) result
      (decodingWeightStageDispatchCode b.loop (fun i => directLeafWeightStageCode b i.val (install i) (stages.code i.val))))

/-- Fixed overhead and a common bound on the per-depth calls. -/
def directLeafWeightsTime (J jStar level stageTime : ℕ) : ℕ :=
  directLeafWeightInitTime J jStar level +
    canonicalDecodingWeightPreparationCost level (3 * (level + 1) + stageTime)

/-- The outer invariant and the installed digit pointer survive each stage. -/
def directLeafWeightSweepKeep {r : ℕ} (b : DirectLeafWeightBanks r) (keep : Fin r → Prop)
    (i : Fin r) : Prop :=
  keep i ∨ i = b.digit 19

set_option maxHeartbeats 1500000 in
open Classical in
/-- Run the concrete wide decoding-weight sweep on the accepted stage picks.
Each stage installs its typed split-root or array-backed selector arguments.
The caller's result register is separate from the retained register invariant.
All memory below the digit slice, including the staged terminal arrays, is retained. -/
theorem direct_leaf_weights_execBounded
    {r W L n jStar level j H span stageTime : ℕ} {cfg : Configuration jStar}
    {u : TaskAt n (firstTreeStage n) jStar level j} {x : Data r}
    (uAncestry : CanonicalTaskAncestry cfg u) (hj : jStar < j) (κ : u.I)
    (p : TabulationPair u.Alphabet (cfg.stage j hj).labels)
    (o : u.O) (s : MaskCoordinate u.X (selectorDegree jStar level) j)
    (b : DirectLeafWeightBanks r) (result : Fin r) (keep : Fin r → Prop)
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (install : Fin (level + 1) → Code Basis.standard r) (setupTime : Fin (level + 1) → ℕ)
    (picks : (i : Fin (level + 1)) → DecodingWeightStagePick n (firstTreeStage n) jStar i.val cfg)
    (hOrd : ∀ i, (picks i).ordinal.val =
      answerMonomialDigit (firstTreeStage n) jStar (level + 1) (u.answerCoord (o, s)).val i)
    (hWeights : List.ofFn (fun i => (picks i).entry.coefficients (picks i).ordinal) =
      canonicalLeafDecodingWeights u hj o κ p s.val)
    (hProvider : ∀ i (v : Data r), (∀ addr < directLeafWeightRadixBase H span, v.mem addr = x.mem addr) →
      let e := (picks i).entry
      DirectCanonicalSelectorProvider stages prepTime rowTime e.task e.component W L H span v.mem)
    (hInstall : ∀ i (reference : Data r),
      (∀ addr < directLeafWeightRadixBase H span, reference.mem addr = x.mem addr) →
      (∀ k, keep k → reference.regs k = x.regs k) →
      let e := (picks i).entry
      DirectLeafWeightStageInstall (W := W) (L := L) (T := setupTime i) (H := H) (span := span)
        b e (DirectSelectorArguments e.task W L H span) (install i) (directLeafWeightSweepKeep b keep) reference)
    (hPlace : ∀ i : Fin (level + 1), DirectLeafWeightStagePlacement b i.val (directLeafWeightSweepKeep b keep))
    (hDigit : b.digit.Injective) (hGather : b.gather.Injective)
    (hDigitLoop : ∀ i k, b.digit i ≠ b.loop k)
    (hInitSource : ∀ i k, directLeafWeightInitSources b i ≠ b.digit k)
    (hDigitKeep : ∀ i, ¬keep (b.digit i))
    (hGatherKeep : ∀ i, ¬directLeafWeightSweepKeep b keep (b.gather i))
    (hResultKeep : ¬directLeafWeightSweepKeep b keep result)
    (hHeaderKeep : ∀ i, keep (b.header i))
    (hHeader : ∀ i, x.regs (b.header i) =
      canonicalSelectorHeaderWords (firstTreeStage n) jStar H span H (H + span) i)
    (hAnswer : x.regs b.answer = (u.answerCoord (o, s)).val)
    (hW : 0 < W) (hStage : (level + 1) * jStar ≤ firstTreeStage n)
    (hSizes : ∀ i < level + 1, MessageDimensionsFit W (firstTreeStage n) jStar i)
    (hRoot : Fits W (2 ^ (firstTreeStage n + 1))) (hRoom : 8 * (level + 1) ≤ span)
    (hFit : Fits W (H + 12 * span)) (hBelow : H + 12 * span ≤ L)
    (hBudget : ∀ i, (picks i).entry.rowLength ≤ span / (level + 1))
    (hTime : ∀ i, setupTime i + (8 + (directSelectorStageTime n (firstTreeStage n) jStar prepTime rowTime i.val +
      (7 * (picks i).entry.rowLength + 10))) ≤ stageTime) :
    ∃ y, ExecBounded W L (directLeafWeightsCode b jStar level stages install result) x y
        (directLeafWeightsTime (firstTreeStage n) jStar level stageTime) ∧
      y.regs result = (directScalarWeight u cfg hj κ p o s).val ∧
      (∀ addr < H + 9 * span, y.mem addr = x.mem addr) ∧
      (∀ i, keep i → y.regs i = x.regs i) := by
  let J := firstTreeStage n
  let count := level + 1
  let rowBudget := span / count
  let left := H + 10 * span
  let frontier := H + 11 * span
  let limit := H + 12 * span
  let right := directLeafWeightDigitBase H span level
  let protect := directLeafWeightSweepKeep b keep
  let stageCode (i : Fin count) := directLeafWeightStageCode b i.val (install i) (stages.code i.val)
  let emit := decodingWeightStageDispatchCode b.loop stageCode
  let rowLength (i : Fin count) := (picks i).entry.rowLength
  let coeff (i : Fin count) := (picks i).entry.coefficients
  have hLoop := (hPlace (0 : Fin (level + 1))).loop
  have hLoopKeep := (hPlace (0 : Fin (level + 1))).loop_keep
  obtain ⟨a, ha, haInit⟩ := direct_leaf_weight_init_execBounded (L := L) (H := H) (span := span) (J := J)
    b hDigit hLoop hDigitLoop hInitSource
    (hHeader 0) hAnswer (hHeader 3) (hHeader 4) hStage hSizes hRoot (u.answerCoord (o, s)).isLt
    hRoom (hFit.of_le (by omega)) (by omega)
  have haMem (addr : ℕ) (ha' : addr < directLeafWeightRadixBase H span) : a.mem addr = x.mem addr :=
    haInit.mem_frame addr (Or.inl ha')
  have haKeep (i : Fin r) (hi : keep i) : a.regs i = x.regs i :=
    haInit.reg_frame i (fun k he => hDigitKeep k (he ▸ hi))
      (fun k he => hLoopKeep k (Or.inl (he ▸ hi)))
  have haHeader (i : Fin 7) : a.regs (b.header i) = canonicalSelectorHeaderWords J jStar H span H (H + span) i :=
    (haKeep _ (hHeaderKeep i)).trans (hHeader i)
  have hCount : Fits W count := hFit.of_le (by dsimp only [count]; omega)
  have hRoomRows : count * rowBudget ≤ span := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self ..
  have hSpace : frontier + count * rowBudget ≤ limit := by dsimp only [frontier, limit]; omega
  have hCallback : TerminalQuerySizedRowCallbackFramed (W := W) (L := L) (d := count) (μ := 1)
      b.loop emit (3 * count + stageTime) left frontier rowBudget protect (fun _ => False) a
      (rowLength := fun i _ => rowLength i) (fun i _ => coeff i) := by
    apply decoding_weight_stage_dispatch_callback b.loop hLoop stageCode hCount protect hLoopKeep _ a coeff
    intro z i _ _ hLow hHigh hMem hRegs
    have hNext : frontier + (i.val + 1) * rowBudget ≤ limit :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)) _).trans hSpace
    have hEnd : z.regs (b.loop 3) + rowLength i ≤ frontier + (i.val + 1) * rowBudget := by
      rw [Nat.add_mul, Nat.one_mul]
      have hRow := hBudget i
      change rowLength i ≤ rowBudget at hRow
      omega
    have hzMem (addr : ℕ) (ha' : addr < directLeafWeightRadixBase H span) : z.mem addr = a.mem addr :=
      hMem addr (Or.inl (ha'.trans_le (by unfold directLeafWeightRadixBase left; omega)))
    let e := (picks i).entry
    obtain ⟨v, hv, hvBase, hvEnd, hvBits, hvMem, hvLoop, hvKeep⟩ :=
      direct_leaf_weight_stage_execBounded b e (install i) (stages.code i.val)
        (DirectSelectorArguments e.task W L H span) protect (hPlace i) a
        (hInstall i a haMem haKeep)
        (fun w hm => hProvider i w (fun addr ha' => (hm addr ha').trans (haMem addr ha')))
        (fun k => Or.inl (hHeaderKeep k)) haHeader hzMem hRegs hW (hEnd.trans hNext) hFit hBelow
    refine ⟨v, hv.mono (hTime i), hvBase.symm.le, ?_, ?_, hvBits, ?_, hvLoop, hvKeep⟩
    · rw [hvBase, hvEnd]
    · rw [hvEnd]
      exact hEnd
    · exact fun addr haddr => hvMem addr (haddr.elim id False.elim)
  have hOrdinals : Block.HoldsList right (List.ofFn fun i => (picks i).ordinal.val) a.mem := by
    simpa only [hOrd] using haInit.digits
  have hReadOnly : right + count ≤ left := by
    unfold right count left directLeafWeightDigitBase directLeafWeightRadixBase
    omega
  have hDisjoint : left + count ≤ frontier := by dsimp only [frontier, left, count]; omega
  obtain ⟨v, hv, ⟨rows, hRows, hRowWeights⟩, _, _, hvMem, hvKeep, hvInputs⟩ :=
    decoding_weight_inputs_execBounded_framed b.loop hLoop emit protect hLoopKeep (fun _ => False)
      (fun _ hf => hf.elim) (fun i => (picks i).ordinal) coeff (canonicalLeafDecodingWeights u hj o κ p s.val)
      hWeights hCallback hW haInit.count haInit.one haInit.base haInit.frontier hOrdinals hReadOnly hDisjoint
      hSpace hFit hBelow
  let c := v.set (b.gather 0) (v.regs (b.loop 2))
  let d := c.set (b.gather 1) (c.regs (b.digit 19))
  have hc : ExecBounded (B := Basis.standard) W L (.op (.copy (b.gather 0) (b.loop 2))) v c 1 :=
    ExecBounded.copy
  have hd : ExecBounded (B := Basis.standard) W L (.op (.copy (b.gather 1) (b.digit 19))) c d 1 :=
    ExecBounded.copy
  have hdLeft : (d.comap b.gather).regs 0 = left :=
    (Data.set_regs_of_ne (hGather.ne (by decide)) _).trans
      ((Data.set_regs_self ..).trans ((hvInputs 2 (by decide)).trans haInit.base))
  have hDigitGather (i : Fin 7) : b.digit 19 ≠ b.gather i := fun he => hGatherKeep i (Or.inr he.symm)
  have hdRight : (d.comap b.gather).regs 1 = right :=
    (Data.set_regs_self ..).trans ((Data.set_regs_of_ne (hDigitGather 0) _).trans
      ((hvKeep _ (Or.inr rfl)).trans haInit.digitBase))
  obtain ⟨g, hg, ⟨hgValue, hgMem⟩, hgRegs⟩ := execBounded_rename_post (x := d) hGather
    (canonical_leaf_decoding_weight_execBounded uAncestry hj o κ p s.val rows hRowWeights hW hdLeft hdRight hRows)
  let y := g.set result (g.regs (b.gather 2))
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy result (b.gather 2))) g y 1 := ExecBounded.copy
  have hTail : ExecBounded W L
      (canonicalDecodingWeightPreparationCode level b.loop b.gather (b.digit 19) result emit) a y
      (canonicalDecodingWeightPreparationCost level (3 * count + stageTime)) := by
    exact (hv.seq (hc.seq (hd.seq (hg.seq hy)))).mono (by unfold canonicalDecodingWeightPreparationCost; omega)
  refine ⟨y, ha.seq hTail, (Data.set_regs_self ..).trans hgValue, ?_, ?_⟩
  · intro addr hAddr
    have hLeft : addr < left := hAddr.trans_le (by unfold left; omega)
    exact (congrFun hgMem addr).trans ((hvMem addr (Or.inl hLeft)).trans (haMem addr hAddr))
  · intro k hk
    have hExcept (i : Fin 7) : b.gather i ≠ k := fun he => hGatherKeep i (Or.inl (he.symm ▸ hk))
    have hResult : k ≠ result := fun he => hResultKeep (Or.inl (he ▸ hk))
    exact (Data.set_regs_of_ne hResult _).trans ((hgRegs k hExcept).trans
      ((Data.set_regs_of_ne (hExcept 1).symm _).trans ((Data.set_regs_of_ne (hExcept 0).symm _).trans
        ((hvKeep k (Or.inl hk)).trans (haKeep k hk)))))

/-- Reuse the accepted component after changes to the weight tables or provider
workspace. The retained component and its two modulus tables lie below slice 9. -/
theorem DirectLeafPreparedComponent.weight_frame
    {r W H J jStar level slot span : ℕ} {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r}
    {trunc : Legacy.Statements.prop_truncation} {hStar : 1 ≤ jStar} {origin x : Data r}
    (hx : DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin x)
    (hj : jStar < J) (hJ : 3 ≤ J)
    (hWork : prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span)
    (hModuli : J + 1 ≤ span) {memory : ℕ → ℕ}
    (hMem : ∀ addr < directLeafWeightRadixBase H span, memory addr = x.mem addr) :
    DirectLeafPreparedComponent decoder header W H J jStar level slot span trunc hStar origin
      (⟨x.regs, memory⟩ : Data r) := by
  have hBase := hWork
  unfold prepComponentWorkspaceEnd prepComponentScalarBase at hBase
  refine ⟨DirectComponentAncestorsResult.frame_before_moduli hx.ancestors hj hJ (fun _ => rfl) ?_,
    ⟨hx.headerAt.initialStage, hx.headerAt.degree, hx.headerAt.scratchBase,
      hx.headerAt.sliceWidth, hx.headerAt.componentBase, hx.headerAt.stageModuliBase⟩, ?_⟩
  · intro addr ha
    exact hMem _ (ha.trans_le (by unfold directLeafWeightRadixBase; omega))
  · intro hv
    obtain ⟨hCut, hDegree, hStages⟩ := hx.modulus hv
    refine ⟨hCut, ?_, ?_⟩
    · intro m hm hle
      exact (hMem _ (by unfold directLeafWeightRadixBase; omega)).trans (hDegree m hm hle)
    · intro j hle
      exact (hMem _ (by unfold directLeafWeightRadixBase; omega)).trans (hStages j hle)

set_option maxHeartbeats 1000000 in
open Classical in
/-- Extract the ordered decoding picks from the occupied component and answer
coordinates. Each pick inherits its exact provider from the corresponding
retained ancestor prefix. -/
theorem direct_leaf_weight_picks_of_retained_ancestors
    {r W L n jStar level j H maxDepth : ℕ}
    {decoder : Fin 144 → Fin r} {header : Fin 7 → Fin r} {origin x : Data r}
    (tower : Legacy.Statements.lem_tower) (trunc : Legacy.Statements.prop_truncation) (hStar : 1 ≤ jStar)
    (u : TaskAt n (firstTreeStage n) jStar level j) (hj : jStar < j)
    (hAncestry : CanonicalTaskAncestry (configuration tower trunc hStar) u)
    (κ : u.I) (p : TabulationPair u.Alphabet ((configuration tower trunc hStar).stage j hj).labels)
    (stages : DirectSelectorStages) (prepTime rowTime : ℕ → ℕ)
    (i : Fin (answerLeafComponents n jStar level * answerLeafLength n jStar level))
    (hJ : 3 ≤ firstTreeStage n) (hBounds : DirectSelectorAncestryBounds n jStar W L H maxDepth level) :
    let cfg := configuration tower trunc hStar
    let J := firstTreeStage n
    let span := n / answerScratchSliceCount maxDepth
    let ans := (u.leafLayout cfg hj).answerCoord.symm i.modNat
    directLeafSlot i.divNat = (u.leafLayout cfg hj).componentCoord (κ, p) →
    DirectLeafPreparedComponent decoder header W H J jStar level i.divNat.val span trunc hStar origin x →
    x.regs (decoder 94) = 1 →
    prepComponentWorkspaceEnd H J jStar (level + 1) ≤ H + span →
    J + 1 ≤ span →
    (∀ memory, (∀ addr < directLeafWeightRadixBase H span, memory addr = x.mem addr) →
      DirectSelectorContinuation (n := n) (W := W) (L := L) (H := H) (stride := span)
        (level := level) (slot := i.divNat.val) stages prepTime rowTime tower trunc hStar memory) →
    ∃ picks : (k : Fin (level + 1)) → DecodingWeightStagePick n J jStar k.val cfg,
      (∀ k, let e := (picks k).entry
        (cfg.pairCoord e.cutoff e.task.letterCoord e.pair).val = componentPairDigit J jStar (level + 1) i.divNat.val k) ∧
      (∀ k, (picks k).ordinal.val = answerMonomialDigit J jStar (level + 1) i.modNat.val k) ∧
      (List.ofFn (fun k => (picks k).entry.coefficients (picks k).ordinal) =
        canonicalLeafDecodingWeights u hj ans.1 κ p ans.2.val) ∧
      (∀ k (v : Data r), (∀ addr < directLeafWeightRadixBase H span, v.mem addr = x.mem addr) →
        let e := (picks k).entry
        DirectCanonicalSelectorProvider stages prepTime rowTime e.task e.component W L H span v.mem) := by
  intro cfg J span ans hSlot hPrepared hValid hWork hModuli hContinuation
  have hSlotValue : i.divNat.val = (u.childComponentCoord cfg hj (κ, p)).val := congrArg Fin.val hSlot
  have hAnswerValue : (u.answerCoord ans).val = i.modNat.val :=
    congrArg Fin.val ((u.leafLayout cfg hj).answerCoord.apply_symm_apply i.modNat)
  have hTop : jStar < J := hj.trans_le (u.stage_eq.trans_le (Nat.sub_le ..))
  obtain ⟨picks, hAncestryAt, hPairAt, hOrdinalAt, hWeights, hPrefixAt⟩ :=
    canonical_decoding_weight_stage_picks_with_prefix hAncestry hj ans.1 κ p ans.2
  refine ⟨picks, ?_, ?_, hWeights, ?_⟩
  · intro k
    simpa only [hSlotValue] using hPairAt k
  · intro k
    simpa only [hAnswerValue] using hOrdinalAt k
  · intro k v hMem
    let e := (picks k).entry
    have hk : k.val ≤ level := Nat.le_of_lt_succ k.isLt
    have hDigits : RetainedSelectorDigits e.task e.component level i.divNat.val hk := by
      intro t
      simpa only [hSlotValue] using hPrefixAt k t
    have hState := hPrepared.weight_frame hTop hJ hWork hModuli hMem
    exact direct_selector_provider_of_retained_digits (x := (⟨x.regs, v.mem⟩ : Data r))
      stages prepTime rowTime tower trunc hStar e.task (hAncestryAt k) e.component hk hDigits hBounds hState hValid (hContinuation v.mem hMem)

/-- Use the canonical leaf's reserved register windows for the direct weight
sweep. Only stages at or below the allocated depth are dispatched. -/
def directCanonicalLeafWeightBanks (maxDepth : ℕ) :
    DirectLeafWeightBanks (canonicalLeafCallbackRegisters maxDepth) where
  header := leafPreparationHeaderBank (canonicalLeafPreparationBanks maxDepth)
  answer := canonicalLeafFoldBank maxDepth 3
  digit := canonicalLeafWeightDigitBank maxDepth
  loop := canonicalLeafWeightSweepBank maxDepth
  gather := canonicalLeafWeightGatherBank maxDepth
  copy := canonicalLeafWeightCopyBank maxDepth
  provider d := if h : d ≤ maxDepth then canonicalLeafWeightProviderBank maxDepth d h
    else fun _ => canonicalLeafComponentReg maxDepth
  length _ := canonicalLeafWeightSetupBank maxDepth 43

/-- The record installer has forty local registers, leaving its output length
slot outside that bank. -/
abbrev directCanonicalLeafWeightWorkBank (maxDepth : ℕ) :
    Fin 40 → Fin (canonicalLeafCallbackRegisters maxDepth) :=
  canonicalLeafWeightSetupBank maxDepth ∘ Fin.castAdd 4

private theorem directCanonicalLeafWeightBanks_provider {maxDepth d : ℕ} (hd : d ≤ maxDepth) :
    (directCanonicalLeafWeightBanks maxDepth).provider d = canonicalLeafWeightProviderBank maxDepth d hd := by
  simp only [directCanonicalLeafWeightBanks, dite_eq_left hd]

/-- The canonical stage banks preserve the prefix and summary register windows.
The caller may use any retained invariant supported on those windows. -/
theorem direct_canonical_leaf_weight_stage_placement
    {maxDepth d : ℕ} (hd : d ≤ maxDepth)
    (keep : Fin (canonicalLeafCallbackRegisters maxDepth) → Prop)
    (hKeep : ∀ k, keep k → k.val < 460 ∨
      (552 ≤ k.val ∧ k.val < 552 + (leafPackedOracleRegisters maxDepth + 180))) :
    DirectLeafWeightStagePlacement (directCanonicalLeafWeightBanks maxDepth) d
      (directLeafWeightSweepKeep (directCanonicalLeafWeightBanks maxDepth) keep) := by
  let b := directCanonicalLeafWeightBanks maxDepth
  let start := 552 + (leafPackedOracleRegisters maxDepth + 180)
  have hProvider (i : Fin (recursiveSelectorRegisters 7 d)) : (b.provider d i).val = start + i.val := by
    rw [directCanonicalLeafWeightBanks_provider hd]
    rfl
  have hLoop : b.loop.Injective := by
    intro i k h
    apply Fin.ext
    have he : 483 + i.val = 483 + k.val := congrArg Fin.val h
    omega
  have hScratch (k : Fin (canonicalLeafCallbackRegisters maxDepth)) (hLow : 483 ≤ k.val)
      (hHigh : k.val < 552 ∨ start ≤ k.val) : ¬directLeafWeightSweepKeep b keep k := by
    rintro (hk | he)
    · have := hKeep k hk
      unfold start at hHigh
      omega
    · have hv : k.val = 460 + 19 := congrArg Fin.val he
      omega
  refine ⟨hLoop, canonical_leaf_weight_copy_bank_injective maxDepth, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [directCanonicalLeafWeightBanks_provider hd]
    exact canonical_leaf_weight_provider_bank_injective maxDepth d hd
  · intro i k h
    have hv := congrArg Fin.val h
    change 65 + (144 + i.val) = (b.provider d ((recursiveSelectorProviderSlots 7 d).global k)).val at hv
    rw [hProvider] at hv
    have := i.isLt
    unfold start at hv
    omega
  · intro i k h
    have hv := congrArg Fin.val h
    change (b.provider d i).val = 483 + k.val at hv
    rw [hProvider] at hv
    have := k.isLt
    unfold start at hv
    omega
  · intro i k h
    have hv : 545 + i.val = 483 + k.val := congrArg Fin.val h
    have := k.isLt
    omega
  · intro i k h
    have hv := congrArg Fin.val h
    change 545 + i.val = (b.provider d k).val at hv
    rw [hProvider] at hv
    have := i.isLt
    unfold start at hv
    omega
  · intro i h
    have hv := congrArg Fin.val h
    change (b.provider d i).val = 501 + 43 at hv
    rw [hProvider] at hv
    unfold start at hv
    omega
  · intro i h
    have hv : 545 + i.val = 501 + 43 := congrArg Fin.val h
    omega
  · intro i
    apply hScratch _ (show 483 ≤ 483 + i.val by omega)
    have := i.isLt
    exact Or.inl (show 483 + i.val < 552 by omega)
  · intro i
    have hl : 483 ≤ (b.provider d i).val := by rw [hProvider]; unfold start; omega
    exact hScratch _ hl (Or.inr (hProvider i ▸ Nat.le_add_right start i.val))
  · intro i
    apply hScratch _ (show 483 ≤ 545 + i.val by omega)
    have := i.isLt
    exact Or.inl (show 545 + i.val < 552 by omega)

end DesignPIR.Lib.RTreeTime
