import DesignPIR.Lib.RTreeTime.DirectScanner
import DesignPIR.Lib.RTreeTime.DirectSharedWords
import DesignPIR.Lib.RAddr.WideDirectRoot
import DesignPIR.Lib.RAddr.WideDirectTransition
import DesignPIR.Lib.RAddr.WideBlockProduct
import DesignPIR.Lib.TreeServers.PathRecords

/-! Evaluate one packed database index in prepared word-array geometry. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM RamKit TreeBuild TreeServers RAddr
open scoped Classical

/-- The scanner supplies the original database index and receives one contribution bit. -/
def directRecordIndexReg : Fin 64 := 53
def directRecordResultReg : Fin 64 := 44
def directRecordWeightReg : Fin 64 := 63

/-- Record buffers A and B are kept in registers 55 and 56. -/
def directRecordBufferReg (inB : Bool) : Fin 64 :=
  if inB then 56 else 55

abbrev directTransitionBank : Fin 21 → Fin 64 := Fin.castAdd 43
abbrev directBlockBank : Fin 27 → Fin 64 := Fin.castAdd 37
private def directRootMatchBank : Fin 7 → Fin 64 := ![53, 2, 3, 10, 30, 11, 12]
private def directRootExpandBank : Fin 10 → Fin 64 := ![53, 7, 1, 0, 11, 12, 13, 14, 15, 16]

private def directBufferArgs (inB : Bool) : Code Basis.standard 64 :=
  .seq (.op (.copy 0 (directRecordBufferReg inB)))
    (.op (.copy 9 (directRecordBufferReg (!inB))))

private def directRecordBegin : Code Basis.standard 64 :=
  .seq (.op (.const 28 1)) (.op (.copy 29 54))

/-- Match against the expanded root shared word. On success, unpack the index and
project it into the second buffer one child letter per physical word. -/
def directRecordRootCode (loadRoot : Code Basis.standard 64) : Code Basis.standard 64 :=
  .seq loadRoot <| .seq (directBufferArgs false) <|
  .seq (binaryRootMatchCode.rename directRootMatchBank) <|
  .branch (.eq 30 28)
    (.seq (expandRecordWordsCode.rename directRootExpandBank)
      (letterArrayProjectCode.rename directTransitionBank))
    (.op (.copy 30 30))

/-- Load a descendant row and project from the current buffer into the other one. -/
def directRecordTransitionCode (loadRow : Code Basis.standard 64) (inB : Bool) :
    Code Basis.standard 64 :=
  .seq loadRow <| .seq (directBufferArgs inB) <|
  .seq (wideDirectTransitionCode.rename directTransitionBank) (.op (.copy 30 10))

def directProductSources (inB : Bool) : Fin 5 → Fin 64 :=
  ![60, 57, 58, 59, directRecordBufferReg inB]
def directProductTargets : Fin 5 → Fin 64 := ![14, 15, 16, 17, 18]

/-- Use the last projected letters and the prepared factor arrays. -/
noncomputable def directRecordProductCode {Alphabet : Type} [Fintype Alphabet] {jStar wordBits : ℕ}
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (inB : Bool) : Code Basis.standard 64 :=
  .seq (copyBank (directProductSources inB) directProductTargets 27) <|
  .seq ((wideBlockProductCode layout wordCode).rename directBlockBank) (.op (.copy 44 20))

/-- Finish immediately with a zero once any compatibility test rejects. -/
def directRecordTailCode (loadRow : ℕ → Code Basis.standard 64)
    (product : Bool → Code Basis.standard 64) :
    ℕ → ℕ → Bool → Code Basis.standard 64
  | 0, _, inB => .branch (.eq 30 28) (product inB) (.op (.const 44 0))
  | d + 1, row, inB => .branch (.eq 30 28)
      (.seq (directRecordTransitionCode (loadRow row) inB)
        (directRecordTailCode loadRow product d (row + 1) (!inB)))
      (.op (.const 44 0))

/-- The first row is the binary root, followed by the remaining transitions.
The last transition projects exactly the block letters consumed by the product. -/
noncomputable def directRecordEvaluatorCode {Alphabet : Type} [Fintype Alphabet] {jStar wordBits : ℕ}
    (depth : ℕ) (loadRoot : Code Basis.standard 64) (loadRow : ℕ → Code Basis.standard 64)
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits)) :
    Code Basis.standard 64 :=
  .seq directRecordBegin <|
  .seq (directRecordRootCode loadRoot) <|
  directRecordTailCode loadRow (directRecordProductCode layout wordCode) depth 1 true

/-- The terminal block words of a compatible original record. -/
noncomputable def directRecordTerminalWords
    {n J jStar j e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) {labels : TruncationLabels j jStar}
    (κ : I) (a : TabulationAddress Alphabet labels) (i : Fin n) :
    Option (Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet) := do
  let z ← componentRecordAt path κ i
  if (fun p : (labels.path a.1.1).sharedPositions => z p) = a.1.2 then
    some (fun ν => z ∘ (labels.path a.1.1).terminalEmbedding ν)
  else none

theorem direct_record_contribution_eq_terminal_words
    {n J jStar j e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) {labels : TruncationLabels j jStar}
    (summaries : BlockSummaryFamily Alphabet labels)
    (κ : I) (a : TabulationAddress Alphabet labels) (i : Fin n) :
    directRecordContribution path summaries κ a i =
      (directRecordTerminalWords path κ a i).elim 0
        (fun words => ∏ ν, (summaries a.1 ν).evaluate (a.2 ν) (words ν)) := by
  unfold directRecordContribution directRecordTerminalWords
  cases h : componentRecordAt path κ i with
  | none => rfl
  | some z =>
    dsimp
    split <;> rfl

/-- The final row belongs to the query's tabulation pair, after the ancestor rows. -/
noncomputable def directRecordSteps
    {n J jStar j e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) {labels : TruncationLabels j jStar}
    (κ : I) (a : TabulationAddress Alphabet labels) (bases : ℕ → ℕ) : List ForwardRecordStep :=
  let prior := canonicalForwardSteps path κ bases
  prior ++ [⟨normalizedRecordDescriptor (pathLetterCoord path) a.1 (bases prior.length),
    flatTerminalPositions a.1.1⟩]

/-- The logical record of a successful full transition is the code of the factor inputs. -/
theorem direct_record_steps_eq_terminal_words
    {n J jStar j e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) {labels : TruncationLabels j jStar}
    (κ : I) (a : TabulationAddress Alphabet labels) (bases : ℕ → ℕ) (i : Fin n) :
    forwardRecordPath (directRecordSteps path κ a bases) (some (pathRootRecord path i)) =
      (directRecordTerminalWords path κ a i).map
        (fun words => (recordCode (childLetterCoord (pathLetterCoord path)) words).val) := by
  unfold directRecordSteps
  simp only [forwardRecordPath, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [show List.foldl (fun z s => s.apply z) (some (pathRootRecord path i))
    (canonicalForwardSteps path κ bases) = _ from canonical_forward_steps_eq_component_record path κ bases i]
  unfold directRecordTerminalWords
  cases hz : componentRecordAt path κ i with
  | none => rfl
  | some z =>
    simp only [Option.map_some, ForwardRecordStep.apply, Option.bind_some]
    unfold normalizedRecordDescriptor
    dsimp only
    rw [record_shared_matches_code_iff]
    split
    next h =>
      rw [project_record_eq_terminal_words (pathLetterCoord path) z
        (fun ν p => (labels.path a.1.1).terminalEmbedding ν p) _
        (flat_terminal_positions_apply a.1.1)]
      simp [Bind.bind, Option.bind, h, Function.comp_def]
    next h => simp [Bind.bind, Option.bind, h]

/-- Successful terminal projection agrees with the address's shared letters. -/
theorem direct_record_terminal_words_agree
    {n J jStar j e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) {labels : TruncationLabels j jStar}
    (κ : I) (a : TabulationAddress Alphabet labels) (i : Fin n)
    {words : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet}
    (h : directRecordTerminalWords path κ a i = some words) :
    ∀ ν, wordConsistent ((labels.path a.1.1).terminalEmbedding ν) a.1.2 (words ν) := by
  unfold directRecordTerminalWords at h
  cases hz : componentRecordAt path κ i with
  | none => simp [hz, Bind.bind, Option.bind] at h
  | some z =>
    by_cases ha : (fun p : (labels.path a.1.1).sharedPositions => z p) = a.1.2
    · have hw : (fun ν => z ∘ (labels.path a.1.1).terminalEmbedding ν) = words := by
        simpa [hz, ha, Bind.bind, Option.bind] using h
      subst words
      intro ν p hp
      exact congrFun ha ⟨(labels.path a.1.1).terminalEmbedding ν p, hp⟩
    · simp [hz, ha, Bind.bind, Option.bind] at h

/-- The callback preserves preparation registers and all addresses chosen by its caller. -/
structure DirectRecordFrame (keep : ℕ → Prop) (x y : Data 64) : Prop where
  regs : ∀ r : Fin 64, 53 ≤ r.val → y.regs r = x.regs r
  mem : ∀ p, keep p → y.mem p = x.mem p

private theorem DirectRecordFrame.trans {keep : ℕ → Prop} {x y z : Data 64}
    (hxy : DirectRecordFrame keep x y) (hyz : DirectRecordFrame keep y z) :
    DirectRecordFrame keep x z :=
  ⟨fun r hr => (hyz.regs r hr).trans (hxy.regs r hr),
    fun p hp => (hyz.mem p hp).trans (hxy.mem p hp)⟩

/-- The match flag and comparison constant at the start of a stage. -/
def DirectRecordStatus (record : Option ℕ) (x : Data 64) : Prop :=
  x.regs 28 = 1 ∧ x.regs 30 = record.isSome.toNat

/-- Logical transitions at the remaining rows. -/
noncomputable def directRecordTrace (steps : ℕ → ForwardRecordStep) :
    ℕ → ℕ → Option ℕ → Option ℕ
  | 0, _, record => record
  | depth + 1, row, record =>
    directRecordTrace steps depth (row + 1) ((steps row).apply record)

theorem directRecordTrace_none (steps : ℕ → ForwardRecordStep) (depth row : ℕ) :
    directRecordTrace steps depth row none = none := by
  induction depth generalizing row with
  | zero => rfl
  | succ depth ih => exact ih (row + 1)

theorem directRecordTrace_eq_forwardRecordPath (steps : ℕ → ForwardRecordStep)
    (rows : List ForwardRecordStep) (row : ℕ) (record : Option ℕ)
    (hrows : ∀ i : Fin rows.length, steps (row + i.val) = rows[i.val]) :
    directRecordTrace steps rows.length row record = forwardRecordPath rows record := by
  induction rows generalizing row record with
  | nil => rfl
  | cons first rest ih =>
    have hfirst : steps row = first := by
      simpa using hrows ⟨0, by simp⟩
    change directRecordTrace steps rest.length (row + 1) ((steps row).apply record) =
      forwardRecordPath rest (first.apply record)
    rw [hfirst]
    apply ih
    intro i
    have hrow := hrows ⟨i.val + 1, by simp⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrow

/-- A prepared root and its descendant rows realize the frozen terminal projection. -/
theorem direct_record_typed_trace
    {n J jStar j e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) {labels : TruncationLabels j jStar}
    (κ : I) (a : TabulationAddress Alphabet labels) (bases : ℕ → ℕ) (i : Fin n)
    (root : ForwardRecordStep) (descendants : List ForwardRecordStep) (steps : ℕ → ForwardRecordStep)
    (hroot : pathRootRecord path i = i.val)
    (hdesc : directRecordSteps path κ a bases = root :: descendants)
    (hrows : ∀ k : Fin descendants.length, steps (1 + k.val) = descendants[k.val]) :
    directRecordTrace steps descendants.length 1 (root.apply (some i.val)) =
      (directRecordTerminalWords path κ a i).map
        (fun words => (recordCode (childLetterCoord (pathLetterCoord path)) words).val) := by
  rw [directRecordTrace_eq_forwardRecordPath steps descendants 1 _ hrows]
  change forwardRecordPath (root :: descendants) (some i.val) = _
  rw [← hdesc, ← hroot]
  exact direct_record_steps_eq_terminal_words path κ a bases i

/-- The Boolean rejection flag and the typed terminal product determine the direct
probe's contribution. -/
theorem direct_record_value_of_typed_trace
    {n J jStar j e D : ℕ} {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    (path : TreeArrayPath n J jStar j e task diamond) {labels : TruncationLabels j jStar}
    (summaries : BlockSummaryFamily Alphabet labels) (κ : I)
    (a : TabulationAddress Alphabet labels) (i : Fin n)
    {record : Option ℕ}
    (h : record = (directRecordTerminalWords path κ a i).map
      (fun words => (recordCode (childLetterCoord (pathLetterCoord path)) words).val)) :
    (if record.isSome then directRecordContribution path summaries κ a i else 0) =
      directRecordContribution path summaries κ a i := by
  rw [h, direct_record_contribution_eq_terminal_words]
  cases directRecordTerminalWords path κ a i <;> simp

/-- Sum the row allowances and the final product allowance, including every branch. -/
def directRecordTailTime (rowTime : ℕ → ℕ) (productTime : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => productTime + 3
  | depth + 1, row => rowTime row + 3 + directRecordTailTime rowTime productTime depth (row + 1)

/-- Each supplied row execution has the exact checked transition on the current
record. The terminal execution consumes the last buffer on the accepting branch. -/
theorem direct_record_tail_code_execBounded {W L : ℕ}
    (loadRow : ℕ → Code Basis.standard 64) (product : Bool → Code Basis.standard 64)
    (steps : ℕ → ForwardRecordStep) (rowTime : ℕ → ℕ) (productTime endRow : ℕ)
    (keep : ℕ → Prop) (Ready : ℕ → Bool → Option ℕ → Data 64 → Prop)
    (value : Option ℕ → F2) (hzero : value none = 0)
    (hrow : ∀ row inB record x, row < endRow →
      Ready row inB (some record) x → DirectRecordStatus (some record) x →
      ∃ y, ExecBounded W L (directRecordTransitionCode (loadRow row) inB) x y (rowTime row) ∧
        Ready (row + 1) (!inB) ((steps row).apply (some record)) y ∧
        DirectRecordStatus ((steps row).apply (some record)) y ∧ DirectRecordFrame keep x y)
    (hproduct : ∀ inB record x, Ready endRow inB (some record) x →
      ∃ y, ExecBounded W L (product inB) x y productTime ∧
        y.regs directRecordResultReg = (value (some record)).val ∧ DirectRecordFrame keep x y)
    (depth row : ℕ) (inB : Bool) (record : Option ℕ) (x : Data 64)
    (hend : row + depth = endRow) (hx : Ready row inB record x) (hstatus : DirectRecordStatus record x) :
    ∃ y, ExecBounded W L (directRecordTailCode loadRow product depth row inB) x y
        (directRecordTailTime rowTime productTime depth row) ∧
      y.regs directRecordResultReg = (value (directRecordTrace steps depth row record)).val ∧
      DirectRecordFrame keep x y := by
  have hreject (x : Data 64) (hs : DirectRecordStatus none x) :
      ¬ (Cond.eq (30 : Fin 64) 28).Holds x := by
    rw [Cond.holds_eq, hs.1, hs.2]
    decide
  have haccept (x : Data 64) (word : ℕ) (hs : DirectRecordStatus (some word) x) :
      (Cond.eq (30 : Fin 64) 28).Holds x := by
    rw [Cond.holds_eq, hs.1, hs.2]
    rfl
  have hclear (x : Data 64) :
      ExecBounded (B := Basis.standard) W L (.op (.const 44 0)) x (x.set 44 0) 1 ∧
        DirectRecordFrame keep x (x.set 44 0) := by
    refine ⟨ExecBounded.const (fits_zero W), ?_⟩
    exact ⟨fun r hr => Data.set_regs_of_ne (by rintro rfl; omega) _, fun _ _ => rfl⟩
  induction depth generalizing row inB record x with
  | zero =>
    cases record with
    | none =>
      exact ⟨x.set 44 0, (ExecBounded.branch_neg (hreject x hstatus) (hclear x).1).mono
        (by simp [directRecordTailTime]), by simp [directRecordResultReg, directRecordTrace, hzero],
        (hclear x).2⟩
    | some word =>
      have hr : row = endRow := by omega
      obtain ⟨y, hy, hyValue, hyFrame⟩ := hproduct inB word x (hr ▸ hx)
      exact ⟨y, (ExecBounded.branch_pos (haccept x word hstatus) hy).mono
        (by simp [directRecordTailTime]), hyValue, hyFrame⟩
  | succ depth ih =>
    cases record with
    | none =>
      exact ⟨x.set 44 0, (ExecBounded.branch_neg (hreject x hstatus) (hclear x).1).mono
        (by simp [directRecordTailTime]; omega), by
          simp [directRecordResultReg, directRecordTrace_none, hzero], (hclear x).2⟩
    | some word =>
      obtain ⟨y, hy, hyReady, hyStatus, hyFrame⟩ := hrow row inB word x (by omega) hx hstatus
      obtain ⟨z, hz, hzValue, hzFrame⟩ :=
        ih (row + 1) (!inB) ((steps row).apply (some word)) y (by omega) hyReady hyStatus
      refine ⟨z, (ExecBounded.branch_pos (haccept x word hstatus) (hy.seq hz)).mono ?_,
        hzValue, hyFrame.trans hzFrame⟩
      simp only [directRecordTailTime]
      omega

private theorem direct_record_begin_exec {W L : ℕ} (x : Data 64) (hW : 0 < W) (keep : ℕ → Prop) :
    ∃ y, ExecBounded W L directRecordBegin x y 2 ∧ y.regs 28 = 1 ∧ y.regs 29 = x.regs 54 ∧
      y.mem = x.mem ∧ DirectRecordFrame keep x y := by
  let y := (x.set 28 1).set 29 (x.regs 54)
  have h₁ : ExecBounded (B := Basis.standard) W L (.op (.const 28 1)) x (x.set 28 1) 1 :=
    ExecBounded.const (fits_one hW.ne')
  have h₂ : ExecBounded (B := Basis.standard) W L (.op (.copy 29 54)) (x.set 28 1) y 1 :=
    ExecBounded.copy
  exact ⟨y, h₁.seq h₂, rfl, rfl, rfl, ⟨fun r hr => by
    have h28 : r ≠ 28 := by rintro rfl; omega
    have h29 : r ≠ 29 := by rintro rfl; omega
    simp [y, Data.set_regs, h28, h29], fun _ _ => rfl⟩⟩

/-- Assemble the record callback from the bounded loaded root, descendant and
terminal kernel executions. The assembler supplies the prepared-state frame and
the frozen typed terminal value for each database index. -/
theorem direct_record_evaluator_oracle
    {W L n J jStar j e D depth rootTime productTime wordBits : ℕ}
    {Alphabet X I O : Type} [Fintype Alphabet]
    {task : PolynomialSelectorTask (Bits n) Alphabet X I O D} {diamond : Alphabet}
    {labels : TruncationLabels j jStar}
    (path : TreeArrayPath n J jStar j e task diamond)
    (summaries : BlockSummaryFamily Alphabet labels) (κ : I) (address : TabulationAddress Alphabet labels)
    (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (db : Bits n) (loadRoot : Code Basis.standard 64) (loadRow : ℕ → Code Basis.standard 64)
    (root : ForwardRecordStep) (steps : ℕ → ForwardRecordStep) (rowTime : ℕ → ℕ)
    (inv : Data 64 → Prop) (keep : ℕ → Prop) (hW : 0 < W)
    (Ready : Fin n → ℕ → Bool → Option ℕ → Data 64 → Prop)
    (value : Fin n → Option ℕ → F2)
    (hzero : ∀ i, value i none = 0)
    (hresult : ∀ i, value i (directRecordTrace steps depth 1 (root.apply (some i.val))) =
      directRecordContribution path summaries κ address i)
    (hframe : ∀ x y, inv x → (∀ r : Fin 64, 54 ≤ r.val → y.regs r = x.regs r) →
      (∀ p, keep p → y.mem p = x.mem p) → inv y)
    (hroot : ∀ i (x y : Data 64), inv x →
      y.regs 53 = i.val → y.regs 28 = 1 → y.regs 29 = x.regs 54 → y.mem = x.mem →
      (∀ r : Fin 64, 54 ≤ r.val → y.regs r = x.regs r) →
      ∃ z, ExecBounded W L (directRecordRootCode loadRoot) y z rootTime ∧
        Ready i 1 true (root.apply (some i.val)) z ∧
        DirectRecordStatus (root.apply (some i.val)) z ∧ DirectRecordFrame keep y z)
    (hrow : ∀ i row inB record x, row < 1 + depth → Ready i row inB (some record) x →
      DirectRecordStatus (some record) x →
      ∃ y, ExecBounded W L (directRecordTransitionCode (loadRow row) inB) x y (rowTime row) ∧
        Ready i (row + 1) (!inB) ((steps row).apply (some record)) y ∧
        DirectRecordStatus ((steps row).apply (some record)) y ∧ DirectRecordFrame keep x y)
    (hproduct : ∀ i inB record x, Ready i (1 + depth) inB (some record) x →
      ∃ y, ExecBounded W L (directRecordProductCode layout wordCode inB) x y productTime ∧
        y.regs directRecordResultReg = (value i (some record)).val ∧ DirectRecordFrame keep x y) :
    DatabaseScanOracleBounded (W := W) (L := L)
      (T := 2 + (rootTime + directRecordTailTime rowTime productTime depth 1))
      (directRecordEvaluatorCode depth loadRoot loadRow layout wordCode)
      directRecordIndexReg directRecordResultReg db (directRecordContribution path summaries κ address) inv keep := by
  intro i _ a ha
  let x := a.set directRecordIndexReg i.val
  obtain ⟨b, hb, hbOne, hb29, hbMem, hbFrame⟩ := direct_record_begin_exec (W := W) (L := L) x hW keep
  have hbIndex : b.regs 53 = i.val := hbFrame.regs 53 (by decide)
  have hIndexFrame (r : Fin 64) (hr : 54 ≤ r.val) : x.regs r = a.regs r :=
    Data.set_regs_of_ne (by rintro rfl; change 54 ≤ 53 at hr; omega) _
  obtain ⟨c, hc, hcReady, hcStatus, hcFrame⟩ := hroot i a b ha hbIndex hbOne
    (hb29.trans (hIndexFrame 54 (by decide))) hbMem
    (fun r hr => (hbFrame.regs r (by omega)).trans (hIndexFrame r hr))
  obtain ⟨y, hy, hyValue, hyFrame⟩ := direct_record_tail_code_execBounded
    loadRow (directRecordProductCode layout wordCode) steps rowTime productTime (1 + depth)
    keep (Ready i) (value i) (hzero i) (hrow i) (hproduct i) depth 1 true _ c rfl hcReady hcStatus
  have hxy := hbFrame.trans (hcFrame.trans hyFrame)
  refine ⟨y, hb.seq (hc.seq hy), hyValue.trans (congrArg ZMod.val (hresult i)), ?_, hxy.mem⟩
  exact hframe a y ha
    (fun r hr => (hxy.regs r (by omega)).trans (hIndexFrame r hr)) hxy.mem

/-- The register state after selecting alternating input and output buffers. -/
def directBufferState (inB : Bool) (x : Data 64) : Data 64 :=
  (x.set 0 (x.regs (directRecordBufferReg inB))).set 9
    (x.regs (directRecordBufferReg (!inB)))

private theorem direct_buffer_args_exec {W L : ℕ} (inB : Bool) (x : Data 64) :
    ExecBounded W L (directBufferArgs inB) x (directBufferState inB x) 2 := by
  cases inB <;> exact ExecBounded.copy.seq ExecBounded.copy

/-- The loaded arguments for the binary root. The projection data is read only
outside the interval where the root index is expanded. -/
structure DirectRecordRootLoaded (W L : ℕ) (keep : ℕ → Prop)
    (step : ForwardRecordStep) (x : Data 64) : Prop where
  binary : step.descriptor.letterBits = 1
  maskWidth : step.descriptor.sharedMask < 2 ^ step.descriptor.recordWidth
  maskLow : x.regs 2 = step.descriptor.sharedMask % 2 ^ W
  expanded : twoWordValue W (x.regs 3) (x.regs 10) =
    TwoServers.expandedSharedWord step.descriptor.sharedMask step.descriptor.sharedWord
      step.descriptor.recordWidth
  expandedLowFits : Fits W (x.regs 3)
  indexFits : Fits W (x.regs 53)
  radixFits : Fits W 2
  letterWidth : x.regs 7 = 1
  positionCount : x.regs 5 * x.regs 6 = step.descriptor.positionCount
  inputFits : Fits W (x.regs 0 + x.regs 1)
  inputBound : x.regs 0 + x.regs 1 ≤ L
  keepInput : ∀ p, keep p → p < x.regs 0 ∨ x.regs 0 + x.regs 1 ≤ p
  keepOutput : ∀ p, keep p → p < x.regs 9 ∨ x.regs 9 + x.regs 8 ≤ p
  project : ∀ b : Data 64, (∀ r : Fin 64, r.val < 10 → b.regs r = x.regs r) →
    (∀ i < x.regs 1, b.mem (x.regs 0 + i) = recordDigit (x.regs 53) 1 i) →
    (∀ p, p < x.regs 0 ∨ x.regs 0 + x.regs 1 ≤ p → b.mem p = x.mem p) →
    LetterArrayProjectCall W L (b.comap directTransitionBank) step.positions (x.regs 53)

/-- Execute the root check, unpack the accepted index, and write the projected letters.
The loader's postcondition describes the prepared root row and address bounds. -/
theorem direct_record_root_code_execBounded {W L loadTime kernelTime outWidth outBits : ℕ}
    {x : Data 64} {step : ForwardRecordStep} {keep : ℕ → Prop}
    (loadRoot : Code Basis.standard 64) (hW : 0 < W)
    (hload : ∃ a, ExecBounded W L loadRoot x a loadTime ∧ DirectRecordFrame keep x a ∧
      a.regs 28 = 1 ∧
      let b := directBufferState false a
      DirectRecordRootLoaded W L keep step b ∧ b.regs 8 = outWidth ∧ b.regs 6 = outBits ∧
      7 * b.regs 1 + 7 + letterArrayProjectTime (b.comap directTransitionBank) + 10 ≤ kernelTime) :
    ∃ y, ExecBounded W L (directRecordRootCode loadRoot) x y (loadTime + kernelTime) ∧
      DirectRecordStatus (step.apply (some (x.regs 53))) y ∧
      (∀ child, step.apply (some (x.regs 53)) = some child → ∀ g < outWidth,
        y.mem (x.regs 56 + g) = recordDigit child outBits g) ∧ DirectRecordFrame keep x y := by
  obtain ⟨a, ha, haFrame, haOne, hReady⟩ := hload
  let b := directBufferState false a
  have hb := direct_buffer_args_exec (W := W) (L := L) false a
  obtain ⟨call, hbWidth, hbBits, hTime⟩ := hReady
  change 7 * b.regs 1 + 7 + letterArrayProjectTime (b.comap directTransitionBank) + 10 ≤ kernelTime at hTime
  have hbIndex : b.regs 53 = x.regs 53 := haFrame.regs 53 (by decide)
  have hbDest : b.regs 9 = x.regs 56 := haFrame.regs 56 (by decide)
  have hMaskFit : Fits W (b.regs 2) := by rw [call.maskLow]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨c, hc, ⟨hcFlag, hcMatch, hcMem⟩, _⟩ :=
    TreeMain.execBounded_rename_post (by decide : directRootMatchBank.Injective)
      (binaryRootMatchCode_bounded (L := L) (b.comap directRootMatchBank)
        hW call.indexFits hMaskFit call.expandedLowFits (step.descriptor.sharedMask / 2 ^ W))
  change c.regs 30 < 2 at hcFlag
  change c.regs 30 = 1 ↔ b.regs 53 &&&
    twoWordValue W (b.regs 2) (step.descriptor.sharedMask / 2 ^ W) =
      twoWordValue W (b.regs 3) (b.regs 10) at hcMatch
  rw [call.maskLow, twoWordValue_split, call.expanded,
    record_mask_eq_expanded_iff_binary call.maskWidth] at hcMatch
  have hcOne : c.regs 28 = 1 := (hc.regs_eq (by decide)).trans haOne
  have hcLow (r : Fin 64) (hr : r.val < 10) : c.regs r = b.regs r :=
    hc.regs_eq ((by decide : ∀ r : Fin 64, r.val < 10 →
      (binaryRootMatchCode.rename directRootMatchBank).Preserves r) r hr)
  have hguard : (Cond.eq (30 : Fin 64) 28).Holds c ↔ c.regs 30 = 1 := by
    rw [Cond.holds_eq, hcOne]
  have happly : step.apply (some (x.regs 53)) =
      if c.regs 30 = 1 then some (projectRecord (b.regs 53) 1 step.positions step.descriptor.positionCount)
      else none := by
    unfold ForwardRecordStep.apply
    rw [Option.bind_some]
    dsimp only
    rw [← hbIndex, call.binary, ← hcMatch]
    by_cases h : c.regs 30 = 1 <;> simp [h]
  have hframeLoad : DirectRecordFrame keep x c := by
    refine ⟨fun r hr => ?_, fun p hp => (congrFun hcMem p).trans (haFrame.mem p hp)⟩
    have hmatchKeep : ∀ r : Fin 64, 53 ≤ r.val →
        (binaryRootMatchCode.rename directRootMatchBank).Preserves r := by decide
    have hbufferKeep : ∀ r : Fin 64, 53 ≤ r.val → (directBufferArgs false).Preserves r := by decide
    exact (hc.regs_eq (hmatchKeep r hr)).trans
      ((hb.regs_eq (hbufferKeep r hr)).trans (haFrame.regs r hr))
  by_cases hmatch : c.regs 30 = 1
  · rw [ite_eq_left hmatch] at happly
    have hc53 : c.regs 53 = b.regs 53 := hc.regs_eq (by decide)
    obtain ⟨d, hd, hdCells, hdFrame, _⟩ :=
      expand_record_words_execBounded (W := W) (L := L) directRootExpandBank (by decide)
        hc53 ((hcLow 7 (by decide)).trans call.letterWidth) (hcLow 1 (by decide)) (hcLow 0 (by decide))
        call.indexFits (by simpa using call.radixFits) call.inputFits call.inputBound
    have hLow (r : Fin 64) (hr : r.val < 10) : d.regs r = b.regs r :=
      (hd.regs_eq ((by decide : ∀ r : Fin 64, r.val < 10 →
        (expandRecordWordsCode.rename directRootExpandBank).Preserves r) r hr)).trans (hcLow r hr)
    have hProj := call.project d hLow hdCells
      (fun p hp => (hdFrame p hp).trans (congrFun hcMem p))
    obtain ⟨y, hy, ⟨_, hyCells, hyFrame⟩, _⟩ :=
      TreeMain.execBounded_rename_post (Fin.castAdd_injective 21 43)
        (letterArrayProjectCode_bounded hProj)
    have htime : letterArrayProjectTime (d.comap directTransitionBank) =
        letterArrayProjectTime (b.comap directTransitionBank) := by
      unfold letterArrayProjectTime
      change d.regs 8 * (11 * d.regs 6 + 12) + 4 = _
      rw [hLow 8 (by decide), hLow 6 (by decide)]
      rfl
    have hyTime : ExecBounded W L (letterArrayProjectCode.rename directTransitionBank) d y
        (letterArrayProjectTime (b.comap directTransitionBank)) := htime ▸ hy
    have hroot : ExecBounded W L (directRecordRootCode loadRoot) x y (loadTime + kernelTime) :=
      (ha.seq (hb.seq (hc.seq (ExecBounded.branch_pos (hguard.mpr hmatch) (hd.seq hyTime))))).mono
        (by omega)
    have hpres := hd.seq hyTime
    have hyOne : y.regs 28 = 1 := (hpres.regs_eq (by decide)).trans hcOne
    have hyFlag : y.regs 30 = 1 := (hpres.regs_eq (by decide)).trans hmatch
    refine ⟨y, hroot, ⟨hyOne, by rw [happly]; exact hyFlag⟩, ?_, hframeLoad.trans ?_⟩
    · intro child hchild g hg
      rw [happly, Option.some.injEq] at hchild
      subst child
      have hg' : g < (d.comap directTransitionBank).regs 8 :=
        (hLow 8 (by decide)).symm ▸ hbWidth.symm ▸ hg
      have h := hyCells g hg'
      change y.mem (d.regs 9 + g) =
        recordDigit (projectRecord (b.regs 53) (d.regs 7) step.positions (d.regs 5 * d.regs 6))
          (d.regs 7 * d.regs 6) g at h
      rwa [hLow 9 (by decide), hbDest, hLow 7 (by decide), call.letterWidth, hLow 5 (by decide),
        hLow 6 (by decide), call.positionCount, hbBits, Nat.one_mul] at h
    · refine ⟨fun r hr => ?_, fun p hp => ?_⟩
      · exact hpres.regs_eq ((by decide : ∀ r : Fin 64, 53 ≤ r.val →
          ((expandRecordWordsCode.rename directRootExpandBank).seq
            (letterArrayProjectCode.rename directTransitionBank)).Preserves r) r hr)
      · have hp' := call.keepOutput p hp
        have hp'' : p < d.regs 9 ∨ d.regs 9 + d.regs 8 ≤ p := by
          simpa only [hLow 9 (by decide), hLow 8 (by decide)] using hp'
        exact (hyFrame p hp'').trans (hdFrame p (call.keepInput p hp))
  · rw [ite_eq_right hmatch] at happly
    have hcZero : c.regs 30 = 0 := by omega
    have hnoop : ExecBounded (B := Basis.standard) W L (.op (.copy 30 30)) c c 1 := by
      simpa [Data.set] using
        (ExecBounded.copy (B := Basis.standard) (w := W) (L := L) (x := c) (d := 30) (s := 30))
    refine ⟨c, (ha.seq (hb.seq (hc.seq (ExecBounded.branch_neg
      (fun h => hmatch (hguard.mp h)) hnoop)))).mono (by omega), ⟨hcOne, ?_⟩, ?_, hframeLoad⟩
    · rw [happly]; exact hcZero
    · rw [happly]; intro child h; contradiction

/-- Execute one checked descendant row. The row loader only needs to establish the
wide transition call and the output interval's frame for the caller. -/
theorem direct_record_transition_code_execBounded {W L loadTime kernelTime record outWidth outBits : ℕ}
    {x : Data 64} {step : ForwardRecordStep} {keep : ℕ → Prop}
    (loadRow : Code Basis.standard 64) (inB : Bool)
    (hload : ∃ a, ExecBounded W L loadRow x a loadTime ∧ DirectRecordFrame keep x a ∧
      a.regs 28 = 1 ∧
      let b := directBufferState inB a
      WideDirectTransitionCall W L (b.comap directTransitionBank) step record ∧
      b.regs 8 = outWidth ∧ b.regs 7 * b.regs 6 = outBits ∧
      (∀ p, keep p → p < b.regs 9 ∨ b.regs 9 + b.regs 8 ≤ p) ∧
      wideDirectTransitionTime (b.comap directTransitionBank) + 3 ≤ kernelTime) :
    ∃ y, ExecBounded W L (directRecordTransitionCode loadRow inB) x y (loadTime + kernelTime) ∧
      DirectRecordStatus (step.apply (some record)) y ∧
      (∀ child, step.apply (some record) = some child → ∀ g < outWidth,
        y.mem (x.regs (directRecordBufferReg (!inB)) + g) = recordDigit child outBits g) ∧
      DirectRecordFrame keep x y := by
  obtain ⟨a, ha, haFrame, haOne, hReady⟩ := hload
  let b := directBufferState inB a
  have hb := direct_buffer_args_exec (W := W) (L := L) inB a
  obtain ⟨call, hbWidth, hbBits, hbKeep, hTime⟩ := hReady
  obtain ⟨c, hc, ⟨hcFlag, hcCells, _, hcFrame⟩, _⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 21 43)
      (wideDirectTransitionCode_bounded call)
  have hc' : ExecBounded W L (wideDirectTransitionCode.rename directTransitionBank) b c
      (wideDirectTransitionTime (b.comap directTransitionBank)) := hc
  change wideDirectTransitionTime (b.comap directTransitionBank) + 3 ≤ kernelTime at hTime
  let y := c.set 30 (c.regs 10)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 30 10)) c y 1 := ExecBounded.copy
  have hRun := hb.seq (hc'.seq hy)
  have hDest : b.regs 9 = x.regs (directRecordBufferReg (!inB)) :=
    haFrame.regs _ (by cases inB <;> decide)
  refine ⟨y, (ha.seq hRun).mono (by omega), ⟨?_, hcFlag⟩, ?_, haFrame.trans ?_⟩
  · exact (hRun.regs_eq (by cases inB <;> decide)).trans haOne
  · intro child hchild g hg
    have h := hcCells child hchild g (hbWidth.symm ▸ hg)
    change c.mem (b.regs 9 + g) = recordDigit child (b.regs 7 * b.regs 6) g at h
    rwa [hDest, hbBits] at h
  · refine ⟨fun r hr => ?_, fun p hp => hcFrame p (hbKeep p hp)⟩
    have hlow : ∀ r : Fin 64, 53 ≤ r.val → (directBufferArgs inB).Preserves r := by
      cases inB <;> decide
    have htransition : ∀ r : Fin 64, 53 ≤ r.val →
        (wideDirectTransitionCode.rename directTransitionBank).Preserves r := by decide
    exact (hy.regs_eq (by
      have hne : r ≠ 30 := by rintro rfl; omega
      change some (30 : Fin 64) ≠ some r
      exact fun he => hne (Option.some.inj he).symm)).trans
      ((hc.regs_eq (htransition r hr)).trans (hb.regs_eq (hlow r hr)))

/-- Read the prepared terminal tables and emit the exact product for a matching record. -/
theorem direct_record_product_code_execBounded
    {Alphabet : Type} [Fintype Alphabet] [Nonempty Alphabet]
    {W L j jStar wordBits : ℕ} {labels : TruncationLabels j jStar} {x : Data 64}
    (data : TruncationData labels) (layout : BlockSummaryLayout Alphabet jStar)
    (wordCode : (Fin (lagrangeWidth jStar) → Alphabet) ≃ Fin (2 ^ wordBits))
    (p : TabulationPair Alphabet labels)
    (h : Fin (truncationBlocks j jStar) → Bits (summaryLength jStar (Fintype.card Alphabet)))
    (word : Fin (truncationBlocks j jStar) → Fin (lagrangeWidth jStar) → Alphabet)
    (ζ : Fin (truncationBlocks j jStar) → StageField jStar)
    (inB : Bool) (keep : ℕ → Prop)
    (hcall : ∀ y : Data 64, y.mem = x.mem →
      (∀ i, y.regs (directProductTargets i) = x.regs (directProductSources inB i)) →
      WideBlockProductCall W L wordCode p h word ζ (y.comap directBlockBank))
    (hfun : ∀ ν c, data.functional p.1 ν c = stageProjection jStar (ζ ν * c))
    (hagree : ∀ ν, wordConsistent ((labels.path p.1).terminalEmbedding ν) p.2 (word ν)) :
    ∃ y, ExecBounded W L (directRecordProductCode layout wordCode inB) x y
        (wideBlockProductTime jStar (Fintype.card Alphabet) wordBits (truncationBlocks j jStar) + 7) ∧
      y.regs directRecordResultReg = (∏ ν, (Block.summaryFamily data layout p ν).evaluate (h ν) (word ν)).val ∧
      DirectRecordFrame keep x y := by
  have hsep : ∀ i j, directProductSources inB i ≠ directProductTargets j := by
    cases inB <;> decide
  obtain ⟨a, ha, haMem, haRegs, haFrame⟩ := copyBank_execBounded (B := Basis.standard)
    (directProductSources inB) directProductTargets 27 (by decide) hsep W L x
  obtain ⟨b, hb, ⟨hbValue, hbMem⟩, hbFrame⟩ :=
    TreeMain.execBounded_rename_post (Fin.castAdd_injective 27 37)
      (wide_block_product_code_execBounded data layout wordCode p h word ζ
        (hcall a haMem haRegs) hfun hagree)
  let y := b.set 44 (b.regs 20)
  have hy : ExecBounded (B := Basis.standard) W L (.op (.copy 44 20)) b y 1 := ExecBounded.copy
  refine ⟨y, (ha.seq (hb.seq hy)).mono (by omega), hbValue, ⟨?_, ?_⟩⟩
  · intro r hr
    have hn : r ≠ 44 := by rintro rfl; omega
    have hbOut (k : Fin 27) : directBlockBank k ≠ r := by
      intro heq
      have hv := congrArg Fin.val heq
      change k.val = r.val at hv
      omega
    have haOut (k : Fin 5) : directProductTargets k ≠ r := by
      intro heq
      have hv := congrArg Fin.val heq
      fin_cases k <;> simp +decide [directProductTargets] at hv <;> omega
    exact (Data.set_regs_of_ne hn _).trans ((hbFrame r hbOut).trans (haFrame r haOut))
  · intro a _
    exact congrFun (hbMem.trans haMem) a

end DesignPIR.Lib.RTreeTime
