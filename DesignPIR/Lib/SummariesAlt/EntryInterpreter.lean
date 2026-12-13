import DesignPIR.Lib.Summaries.PathEvaluation
import DesignPIR.Lib.Summaries.PowerBasisCode
import DesignPIR.Lib.SummariesAlt.EntryGeneratorReady
import DesignPIR.Lib.Summaries.LiftMasks
import DesignPIR.Lib.Tables.TabulateLoops
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.BoundedExec

/-! # Interpreting an entry plan with a word-RAM oracle -/

namespace DesignPIR.Lib.SummariesAlt

set_option autoImplicit false

open Cslib.WordRAM DesignPIR.Lib.Summaries DesignPIR.Lib.RamKit DesignPIR.Lib.Tables

/-- The argument and result slots of a top-stage entry oracle. -/
structure EntryOracleRegs (r : ℕ) where
  mask : Fin r
  result : Fin r

/-- The entry evaluator reserves the first 32 registers for its own state. -/
def entryOracleBank (r : ℕ) (i : Fin r) : Fin (r + 32) :=
  ⟨32 + i.val, by have := i.isLt; omega⟩

theorem entry_oracle_bank_injective (r : ℕ) : Function.Injective (entryOracleBank r) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  simp only [entryOracleBank] at e
  omega

/-- The one-word position mask delivered to the top-stage entry oracle. -/
def entryMask {top : ℕ} (u : Finset (Fin (lagrangeWidth top))) : ℕ :=
  u.sort.foldl (fun mask i => mask ||| (1 <<< i.val)) 0

/-- Each instruction writes one stack slot. A Horner instruction reads the current
accumulator, the next term, and the shared base when the term selects it. -/
inductive EntryInstruction (top : ℕ) where
  | query (dst : ℕ) (u : Finset (Fin (lagrangeWidth top)))
  | child (dst stage point : ℕ)
  | horner (dst stage point : ℕ) (selected : Bool)
  | clear (dst : ℕ)

/-- Eight words per instruction, with stack offsets relative to the scratch base.
The child evaluation reads its destination in place. The base and term for a
Horner step are at `dst + 1` and `dst + 2`. -/
noncomputable def EntryInstruction.words {top : ℕ} : EntryInstruction top → Fin 8 → ℕ
  | .query dst u => ![0, dst, entryMask u, 0, 0, 0, 0, 0]
  | .child dst j point => ![1, dst, dst, stageFieldDegree (j + 1), 0,
      stageFieldDegree j, stageModulus j, point]
  | .horner dst j point select => ![2, dst, dst + 2, select.toNat, dst + 1,
      stageFieldDegree j, stageModulus j, point]
  | .clear dst => ![3, dst, 0, 0, 0, 0, 0, 0]

/-- The output offset of a stream instruction. -/
def EntryInstruction.destination {top : ℕ} : EntryInstruction top → ℕ
  | .query dst _ | .child dst _ _ | .horner dst _ _ _ | .clear dst => dst

noncomputable def entryStackValue (stage word : ℕ) : StageField stage :=
  stageElement stage (word % 2 ^ stageFieldDegree stage)

theorem entry_stack_value_word (j : ℕ) (x : StageField j) :
    entryStackValue j (stageWord j x) = x := by
  rw [entryStackValue, Nat.mod_eq_of_lt (stage_word_lt j x), stage_element_stage_word]

/-- The stream is interpreted against its current stack and the top-stage entry vector. -/
noncomputable def EntryInstruction.value {top : ℕ} (y : StageEntries top) (stack : ℕ → ℕ) :
    EntryInstruction top → ℕ
  | .query _ u => stageWord top (y u)
  | .child dst stage point => stageWord stage
      (evalWordFrom (stack dst) (stageElement stage point) 0 (stageFieldDegree (stage + 1)))
  | .horner dst stage point selected => stageWord stage
      (entryStackValue stage (stack dst) * stageElement stage point + (entryStackValue stage (stack (dst + 2)) +
        if selected then entryStackValue stage (stack (dst + 1)) else 0))
  | .clear _ => 0

/-- Emit the postfix instructions that evaluate an entry plan into stack slot `dst`. -/
noncomputable def entryStream {top stage : ℕ} (plan : EntryPlan top stage) (dst : ℕ) :
    List (EntryInstruction top) :=
  EntryPlan.rec (motive := fun _ _ => ℕ → List (EntryInstruction top))
    (fun u dst => [.query dst u])
    (fun {stage m} point selected _ _ base terms dst =>
      base (dst + 1) ++ [.clear dst] ++ ((List.finRange m).reverse.flatMap fun i =>
        terms i (dst + 2) ++ [.horner dst stage (stageWord stage point) (selected i)]))
    (fun {stage} point _ src dst => src dst ++ [.child dst stage (stageWord stage point)]) plan dst

/-- The effect of an instruction on its stack. -/
noncomputable def EntryInstruction.step {top : ℕ} (y : StageEntries top) (stack : ℕ → ℕ)
    (ins : EntryInstruction top) : ℕ → ℕ :=
  Function.update stack ins.destination (ins.value y stack)

/-- The effect of the instruction stream on its stack. -/
noncomputable def entryStreamEval {top : ℕ} (y : StageEntries top)
    (code : List (EntryInstruction top)) (stack : ℕ → ℕ) : ℕ → ℕ :=
  code.foldl (EntryInstruction.step y) stack

private theorem entry_stream_eval_append {top : ℕ} (y : StageEntries top)
    (a b : List (EntryInstruction top)) (stack : ℕ → ℕ) :
    entryStreamEval y (a ++ b) stack = entryStreamEval y b (entryStreamEval y a stack) :=
  List.foldl_append

theorem entry_stream_eval_cons {top : ℕ} (y : StageEntries top)
    (ins : EntryInstruction top) (code : List (EntryInstruction top)) (stack : ℕ → ℕ) :
    entryStreamEval y (ins :: code) stack = entryStreamEval y code (ins.step y stack) := rfl

private theorem entry_stream_destination_ge {top stage : ℕ} (plan : EntryPlan top stage)
    (dst : ℕ) {ins : EntryInstruction top} (hi : ins ∈ entryStream plan dst) :
    dst ≤ ins.destination := by
  induction plan generalizing dst with
  | query u =>
    simp only [entryStream, List.mem_singleton] at hi
    subst ins
    exact le_rfl
  | child point src ih =>
    simp only [entryStream, List.mem_append, List.mem_singleton] at hi
    rcases hi with h | rfl
    · exact ih dst h
    · exact le_rfl
  | @lower stage m point selected base terms ihBase ihTerms =>
    simp only [entryStream, List.mem_append, List.mem_singleton, List.mem_flatMap] at hi
    rcases hi with (h | rfl) | ⟨i, _, h | rfl⟩
    · exact (Nat.le_succ dst).trans (ihBase (dst + 1) h)
    · exact le_rfl
    · exact (Nat.le_add_right dst 2).trans (ihTerms i (dst + 2) h)
    · exact le_rfl

private theorem stream_eval_eq_of_destination_ne {top : ℕ} (y : StageEntries top)
    (code : List (EntryInstruction top)) (stack : ℕ → ℕ) (p : ℕ)
    (h : ∀ ins ∈ code, p ≠ ins.destination) : entryStreamEval y code stack p = stack p := by
  induction code generalizing stack with
  | nil => rfl
  | cons ins code ih =>
    rw [entry_stream_eval_cons, ih _ (fun i hi => h i (List.mem_cons_of_mem _ hi)),
      EntryInstruction.step, Function.update_of_ne (h ins (List.mem_cons_self ..))]

/-- A compiled plan uses only its destination and later stack slots. -/
theorem entry_stream_eval_eq_of_lt {top stage : ℕ} (plan : EntryPlan top stage)
    (y : StageEntries top) (stack : ℕ → ℕ) {p dst : ℕ} (h : p < dst) :
    entryStreamEval y (entryStream plan dst) stack p = stack p := by
  exact stream_eval_eq_of_destination_ne y _ stack p fun ins hi =>
    (h.trans_le (entry_stream_destination_ge plan dst hi)).ne

private theorem horner_reverse_finRange {K : Type*} [CommSemiring K] {m : ℕ}
    (point : K) (v : Fin m → K) :
    (List.finRange m).reverse.foldl (fun acc i => acc * point + v i) 0 =
      ∑ i : Fin m, point ^ i.val * v i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.reverse_cons, List.foldl_append, ← List.map_reverse,
      List.foldl_map, ih (fun i => v i.succ), Fin.sum_univ_succ]
    change (∑ i : Fin m, point ^ i.val * v i.succ) * point + v 0 =
      point ^ 0 * v 0 + ∑ i : Fin m, point ^ (i.val + 1) * v i.succ
    rw [pow_zero, one_mul, add_comm, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ac_rfl

/-- The compiled stream returns the same coordinate as the typed entry plan. -/
theorem entry_stream_eval {top stage : ℕ} (plan : EntryPlan top stage) (y : StageEntries top)
    (stack : ℕ → ℕ) (dst : ℕ) :
    entryStreamEval y (entryStream plan dst) stack dst = stageWord stage (plan.eval y) := by
  induction plan generalizing stack dst with
  | query u =>
    simp [entryStream, entryStreamEval, EntryInstruction.step, EntryInstruction.destination,
      EntryInstruction.value]
  | child point src ih =>
    rw [EntryPlan.eval_child]
    simp only [entryStream, entry_stream_eval_append, entry_stream_eval_cons]
    change (EntryInstruction.child dst _ (stageWord _ point)).step y (entryStreamEval y (entryStream src dst) stack) dst = _
    rw [EntryInstruction.step, EntryInstruction.destination, Function.update_self,
      EntryInstruction.value, ih, stage_element_stage_word, evalWordFrom_stageWord]
  | @lower stage m point selected base terms ihBase ihTerms =>
    let v (i : Fin m) := (terms i).eval y + if selected i then base.eval y else 0
    let commands (i : Fin m) := entryStream (terms i) (dst + 2) ++ [.horner dst stage (stageWord stage point) (selected i)]
    have hfold (indices : List (Fin m)) (start : ℕ → ℕ) (acc : StageField stage)
        (ha : start dst = stageWord stage acc) (hb : start (dst + 1) = stageWord stage (base.eval y)) :
        entryStreamEval y (indices.flatMap commands) start dst =
          stageWord stage (indices.foldl (fun val i => val * point + v i) acc) := by
      induction indices generalizing start acc with
      | nil => exact ha
      | cons i indices ih =>
        let afterTerm := entryStreamEval y (entryStream (terms i) (dst + 2)) start
        let afterStep := (EntryInstruction.horner dst stage (stageWord stage point) (selected i)).step y afterTerm
        have hsame : afterTerm dst = stageWord stage acc :=
          (entry_stream_eval_eq_of_lt (terms i) y start (by omega)).trans ha
        have hbase : afterTerm (dst + 1) = stageWord stage (base.eval y) :=
          (entry_stream_eval_eq_of_lt (terms i) y start (by omega)).trans hb
        have hterm : afterTerm (dst + 2) = stageWord stage ((terms i).eval y) := ihTerms i _ _
        have hstep : afterStep dst = stageWord stage (acc * point + v i) := by
          simp only [afterStep, EntryInstruction.step, EntryInstruction.destination, Function.update_self,
            EntryInstruction.value, hsame, hbase, hterm, entry_stack_value_word, stage_element_stage_word, v]
        have hkeep : afterStep (dst + 1) = stageWord stage (base.eval y) := by
          rw [show afterStep (dst + 1) = afterTerm (dst + 1) from
            Function.update_of_ne (show dst + 1 ≠ dst by omega) _ _, hbase]
        simp only [List.flatMap_cons, commands, entry_stream_eval_append, entry_stream_eval_cons,
          List.foldl_cons]
        exact ih afterStep (acc * point + v i) hstep hkeep
    let afterBase := entryStreamEval y (entryStream base (dst + 1)) stack
    let initial := (EntryInstruction.clear dst).step y afterBase
    have hzero : initial dst = stageWord stage 0 := by
      simp [initial, EntryInstruction.step, EntryInstruction.destination, EntryInstruction.value, stage_word_zero]
    have hbase : initial (dst + 1) = stageWord stage (base.eval y) := by
      rw [show initial (dst + 1) = afterBase (dst + 1) from Function.update_of_ne (show dst + 1 ≠ dst by omega) _ _]
      exact ihBase stack (dst + 1)
    change entryStreamEval y (entryStream base (dst + 1) ++ [.clear dst] ++
      (List.finRange m).reverse.flatMap commands) stack dst = _
    rw [entry_stream_eval_append, entry_stream_eval_append]
    change entryStreamEval y ((List.finRange m).reverse.flatMap commands) initial dst = _
    rw [hfold _ initial 0 hzero hbase, horner_reverse_finRange, EntryPlan.eval_lower]

namespace EntryRegs

variable {r : ℕ}

abbrev cursor : Fin (r + 32) := ⟨0, by omega⟩
abbrev streamEnd : Fin (r + 32) := ⟨1, by omega⟩
abbrev stackBase : Fin (r + 32) := ⟨2, by omega⟩
abbrev result : Fin (r + 32) := ⟨3, by omega⟩
abbrev tag : Fin (r + 32) := ⟨4, by omega⟩
abbrev dst : Fin (r + 32) := ⟨5, by omega⟩
abbrev a : Fin (r + 32) := ⟨6, by omega⟩
abbrev b : Fin (r + 32) := ⟨7, by omega⟩
abbrev c : Fin (r + 32) := ⟨8, by omega⟩
abbrev degree : Fin (r + 32) := ⟨9, by omega⟩
abbrev modulus : Fin (r + 32) := ⟨10, by omega⟩
abbrev point : Fin (r + 32) := ⟨11, by omega⟩
abbrev one : Fin (r + 32) := ⟨12, by omega⟩
abbrev zero : Fin (r + 32) := ⟨13, by omega⟩
abbrev two : Fin (r + 32) := ⟨14, by omega⟩
abbrev tmp : Fin (r + 32) := ⟨15, by omega⟩

end EntryRegs

section EntryInterpreterMachine

open EntryRegs

def entryFieldBank (r : ℕ) {n : ℕ} (hn : n ≤ 16) (i : Fin n) : Fin (r + 32) :=
  ⟨16 + i.val, by have := i.isLt; omega⟩

theorem entry_field_bank_injective (r : ℕ) {n : ℕ} (hn : n ≤ 16) :
    Function.Injective (entryFieldBank r hn) := by
  intro i j h
  apply Fin.ext
  have e := congrArg Fin.val h
  simp only [entryFieldBank] at e
  omega

def entryReadCode {r : ℕ} : Code Basis.standard (r + 32) :=
  ram[
    tag ← *cursor; cursor ← cursor + one;
    dst ← *cursor; cursor ← cursor + one;
    a ← *cursor; cursor ← cursor + one;
    b ← *cursor; cursor ← cursor + one;
    c ← *cursor; cursor ← cursor + one;
    degree ← *cursor; cursor ← cursor + one;
    modulus ← *cursor; cursor ← cursor + one;
    point ← *cursor; cursor ← cursor + one
  ]

def entryQueryCode {r : ℕ} (oracle : Code Basis.standard r) (slots : EntryOracleRegs r) :
    Code Basis.standard (r + 32) :=
  let maskArg := entryOracleBank r slots.mask
  let oracleResult := entryOracleBank r slots.result
  ram[maskArg ← a; ⟪oracle.rename (entryOracleBank r)⟫; result ← oracleResult]

def entryChildCode {r : ℕ} : Code Basis.standard (r + 32) :=
  let bank := entryFieldBank r (n := 16) (by decide)
  let out := bank 0
  let coeff := bank 1
  let atPoint := bank 2
  let poly := bank 3
  let d := bank 4
  let count := bank 5
  ram[
    tmp ← stackBase + a; coeff ← *tmp; atPoint ← point;
    poly ← modulus; d ← degree; count ← b;
    ⟪powerBasisCode.rename bank⟫; result ← out
  ]

def entryHornerCode {r : ℕ} : Code Basis.standard (r + 32) :=
  let bank := entryFieldBank r (n := 9) (by decide)
  let lhs := bank 0
  let rhs := bank 1
  let poly := bank 2
  let d := bank 3
  let prod := bank 4
  ram[
    tmp ← stackBase + dst; lhs ← *tmp; tag ← one <<< degree; lhs ← lhs % tag; rhs ← point;
    poly ← modulus; d ← degree; ⟪fieldMulCode.rename bank⟫;
    tmp ← stackBase + a; result ← *tmp; result ← result % tag;
    if b = one then [tmp ← stackBase + c; tmp ← *tmp; tmp ← tmp % tag;
      result ← result ^^^ tmp] else [result ← result];
    result ← prod ^^^ result
  ]

def entryDispatchCode {r : ℕ} (oracle : Code Basis.standard r) (slots : EntryOracleRegs r) :
    Code Basis.standard (r + 32) :=
  ram[
    if tag = zero then [⟪entryQueryCode oracle slots⟫] else [
      if tag = one then [⟪entryChildCode⟫] else [
        if tag = two then [⟪entryHornerCode⟫] else [result ← #0]
      ]
    ]
  ]

def entryStoreCode {r : ℕ} : Code Basis.standard (r + 32) :=
  ram[tmp ← stackBase + dst; *tmp ← result]

def entryInstructionCode {r : ℕ} (oracle : Code Basis.standard r)
    (slots : EntryOracleRegs r) : Code Basis.standard (r + 32) :=
  .seq entryReadCode (.seq (entryDispatchCode oracle slots) entryStoreCode)

/-- Evaluate the stream from register 0 up to the end address in register 1. Register
2 holds the scratch stack base, and the value in the first slot is returned in register
3. The stream and stack use disjoint word ranges. -/
def entryInterpreterCode {r : ℕ} (oracle : Code Basis.standard r) (slots : EntryOracleRegs r) :
    Code Basis.standard (r + 32) :=
  ram[
    zero ← #0; one ← #1; two ← #2;
    while cursor < streamEnd do [⟪entryInstructionCode oracle slots⟫];
    result ← *stackBase
  ]

/-- A caller may use its own scratch memory. The oracle invariant must survive stores
within the interpreter stack. The oracle is required only on position sets within `cap`. -/
structure EntryOracleSpec {r top : ℕ} (W cap cost oracleBase oracleWords stack stackWords : ℕ)
    (oracle : Code Basis.standard r) (slots : EntryOracleRegs r) (values : StageEntries top)
    (invariant : Data r → Prop) : Prop where
  exec : ∀ (x : Data r) (u : Finset (Fin (lagrangeWidth top))), invariant x → u.card ≤ cap →
    ∃ y, ExecWithin W oracle (x.set slots.mask (entryMask u)) y cost ∧
      y.regs slots.result = stageWord top (values u) ∧ invariant y ∧ FrameWords x y oracleBase oracleWords
  store : ∀ (x : Data r) {p v : ℕ}, invariant x → stack ≤ p → p < stack + stackWords →
    Fits W v → invariant (x.write p v)

theorem entry_oracle_bank_ne {r : ℕ} {i : Fin (r + 32)} (hi : i.val < 32)
    (j : Fin r) : entryOracleBank r j ≠ i := by
  intro h
  have e := congrArg Fin.val h
  simp only [entryOracleBank] at e
  omega

theorem entry_field_bank_ne {r n : ℕ} (hn : n ≤ 16) {i : Fin (r + 32)}
    (hi : i.val < 16 ∨ 32 ≤ i.val) (j : Fin n) : entryFieldBank r hn j ≠ i := by
  intro h
  have e := congrArg Fin.val h
  have hj := j.isLt
  simp only [entryFieldBank] at e
  omega

theorem entry_query_code_exec {r W top cap cost oracleBase oracleWords stack stackWords : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpec W cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (u : Finset (Fin (lagrangeWidth top))) (hu : u.card ≤ cap)
    (hx : invariant (x.comap (entryOracleBank r))) (hm : x.regs a = entryMask u) :
    ∃ y, ExecWithin W (entryQueryCode oracle slots) x y (cost + 2) ∧
      y.regs result = stageWord top (values u) ∧ invariant (y.comap (entryOracleBank r)) ∧
      FrameWords x y oracleBase oracleWords ∧
      ∀ i : Fin (r + 32), i.val < 32 → i ≠ result → y.regs i = x.regs i := by
  let bank := entryOracleBank r
  let q := x.set (bank slots.mask) (x.regs a)
  have hc : q.comap bank = (x.comap bank).set slots.mask (entryMask u) := by
    dsimp only [q]
    rw [Data.comap_set (entry_oracle_bank_injective r), hm]
  obtain ⟨z, hz, hpost, hregs⟩ := ExecWithin.rename_post (entry_oracle_bank_injective r)
    (x := q) (Q := fun y => y.regs slots.result = stageWord top (values u) ∧
      invariant y ∧ FrameWords (x.comap bank) y oracleBase oracleWords)
    (hc.symm ▸ h.exec (x.comap bank) u hx hu)
  obtain ⟨hres, hinv, hframe⟩ := hpost
  let y := z.set result (z.regs (bank slots.result))
  refine ⟨y, ?_, ?_, ?_, hframe, ?_⟩
  · unfold entryQueryCode
    exact (ExecWithin.copy.seq (hz.seq ExecWithin.copy)).mono (by omega)
  · exact (Data.set_regs_self _ _ _).trans hres
  · dsimp only [y]
    rw [Data.comap_set_of_forall_ne _ _ _ (entry_oracle_bank_ne (show 3 < 32 by decide))]
    exact hinv
  · intro i hi hir
    dsimp only [y]
    rw [Data.set_regs_of_ne hir, hregs i (entry_oracle_bank_ne hi)]
    exact Data.set_regs_of_ne ((entry_oracle_bank_ne hi slots.mask).symm) _

def entryHeaderReg (r : ℕ) (i : Fin 8) : Fin (r + 32) :=
  ⟨4 + i.val, by have := i.isLt; omega⟩

theorem entry_read_code_exec {r W : ℕ} {x : Data (r + 32)} (words : Fin 8 → ℕ)
    (hone : x.regs one = 1) (hf : Fits W (x.regs cursor + 8))
    (hwords : ∀ i : Fin 8, x.mem (x.regs cursor + i.val) = words i) :
    ∃ y, ExecWithin W entryReadCode x y 16 ∧
      y.regs cursor = x.regs cursor + 8 ∧ (∀ i, y.regs (entryHeaderReg r i) = words i) ∧
      (∀ i : Fin (r + 32), i.val ∈ ({1, 2} : Finset ℕ) ∨ 12 ≤ i.val → y.regs i = x.regs i) ∧
      y.mem = x.mem := by
  have hfit (i : ℕ) (hi : i ≤ 8) : Fits W (x.regs cursor + i) := hf.of_le (by omega)
  have h1 := hfit 1 (by decide)
  have h2 := hfit 2 (by decide)
  have h3 := hfit 3 (by decide)
  have h4 := hfit 4 (by decide)
  have h5 := hfit 5 (by decide)
  have h6 := hfit 6 (by decide)
  have h7 := hfit 7 (by decide)
  have m0 := hwords 0
  have m1 : x.mem (x.regs cursor + 1) = words 1 := hwords 1
  have m2 : x.mem (x.regs cursor + 2) = words 2 := hwords 2
  have m3 : x.mem (x.regs cursor + 3) = words 3 := hwords 3
  have m4 : x.mem (x.regs cursor + 4) = words 4 := hwords 4
  have m5 : x.mem (x.regs cursor + 5) = words 5 := hwords 5
  have m6 : x.mem (x.regs cursor + 6) = words 6 := hwords 6
  have m7 : x.mem (x.regs cursor + 7) = words 7 := hwords 7
  simp only [Fin.isValue, Fin.val_zero, Nat.add_zero] at m0
  unfold entryReadCode
  wram_exec [hone, h1, h2, h3, h4, h5, h6, h7, hf, Nat.add_assoc]
  wram_simp [hone, m0, m1, m2, m3, m4, m5, m6, m7, Nat.add_assoc]
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [entryHeaderReg, Data.set_regs]
  · intro i hi
    have hn (j : ℕ) (hj : j = 0 ∨ 4 ≤ j ∧ j < 12) (k : Fin (r + 32)) (hk : k.val = j) : i ≠ k := by
      intro e
      have := congrArg Fin.val e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    simp only [Data.set_regs_of_ne (hn 0 (by decide) cursor rfl),
      Data.set_regs_of_ne (hn 4 (by decide) tag rfl), Data.set_regs_of_ne (hn 5 (by decide) dst rfl),
      Data.set_regs_of_ne (hn 6 (by decide) a rfl), Data.set_regs_of_ne (hn 7 (by decide) b rfl),
      Data.set_regs_of_ne (hn 8 (by decide) c rfl), Data.set_regs_of_ne (hn 9 (by decide) degree rfl),
      Data.set_regs_of_ne (hn 10 (by decide) modulus rfl), Data.set_regs_of_ne (hn 11 (by decide) point rfl)]

theorem entry_child_code_exec {r W j : ℕ} {x : Data (r + 32)}
    (atPoint : StageField j) (hW : stageFieldDegree j < W)
    (hAddr : Fits W (x.regs stackBase + x.regs a))
    (hWord : Fits W (x.mem (x.regs stackBase + x.regs a)))
    (hCount : x.regs b = stageFieldDegree (j + 1)) (hCountFit : Fits W (stageFieldDegree (j + 1)))
    (hPoint : x.regs point = stageWord j atPoint) (hMod : x.regs modulus = stageModulus j)
    (hDegree : x.regs degree = stageFieldDegree j) :
    ∃ y, ExecWithin W entryChildCode x y
        (stageFieldDegree (j + 1) * (11 * stageFieldDegree j + 14) + 13) ∧
      y.regs result = stageWord j
        (evalWordFrom (x.mem (x.regs stackBase + x.regs a)) atPoint 0 (stageFieldDegree (j + 1))) ∧
      y.mem = x.mem ∧
      ∀ i : Fin (r + 32), (i.val < 16 ∨ 32 ≤ i.val) → i ≠ tmp → i ≠ result → y.regs i = x.regs i := by
  let bank := entryFieldBank r (n := 16) (by decide)
  unfold entryChildCode
  wram_exec [hAddr]
  apply WP.name
  intro prep hprep
  have hc (i : Fin 16) : (prep.comap bank).regs i = prep.regs (bank i) := rfl
  have hp1 : (prep.comap bank).regs 1 = x.mem (x.regs stackBase + x.regs a) := by
    rw [hc, hprep]
    rfl
  have hp2 : (prep.comap bank).regs 2 = stageWord j atPoint := by
    rw [hc, hprep]
    exact hPoint
  have hp3 : (prep.comap bank).regs 3 = stageModulus j := by
    rw [hc, hprep]
    exact hMod
  have hp4 : (prep.comap bank).regs 4 = stageFieldDegree j := by
    rw [hc, hprep]
    exact hDegree
  have hp5 : (prep.comap bank).regs 5 = stageFieldDegree (j + 1) := by
    rw [hc, hprep]
    exact hCount
  obtain ⟨state, hcall, hstate, hkeep⟩ := ExecWithin.rename_post (entry_field_bank_injective r (by decide))
    (powerBasisCode_exec hW (prep.comap bank) atPoint hp2 hp3 hp4 (hp1.symm ▸ hWord) (hp5.symm ▸ hCountFit))
  rw [hp5] at hcall
  apply WP.of_execWithin hcall
  wram_exec
  have hresult : state.regs (bank 0) = stageWord j
      (evalWordFrom (x.mem (x.regs stackBase + x.regs a)) atPoint 0 (stageFieldDegree (j + 1))) := by
    rw [← hp1, ← hp5]
    exact hstate.1
  have hmem : state.mem = x.mem := by
    have e := hstate.2.2.2.2.2.2
    change state.mem = prep.mem at e
    rw [e, hprep]
    rfl
  wram_simp [hmem]
  refine ⟨hresult, ?_⟩
  intro i hi ht hr
  rw [Data.set_regs_of_ne hr, hkeep i (entry_field_bank_ne (by decide) hi), hprep]
  have hBank (k : Fin 16) : i ≠ bank k := fun e => entry_field_bank_ne (n := 16) (by decide) hi k e.symm
  rw [Data.set_regs_of_ne (hBank 5), Data.set_regs_of_ne (hBank 4),
    Data.set_regs_of_ne (hBank 3), Data.set_regs_of_ne (hBank 2), Data.set_regs_of_ne (hBank 1),
    Data.set_regs_of_ne ht]

theorem entry_horner_code_exec {r W j : ℕ} {x : Data (r + 32)}
    (atPoint : StageField j) (selected : Bool) (hW : stageFieldDegree j < W)
    (hAddrD : Fits W (x.regs stackBase + x.regs dst))
    (hAddrA : Fits W (x.regs stackBase + x.regs a))
    (hAddrC : Fits W (x.regs stackBase + x.regs c))
    (hSelect : x.regs b = selected.toNat) (hOne : x.regs one = 1)
    (hPoint : x.regs point = stageWord j atPoint) (hMod : x.regs modulus = stageModulus j)
    (hDegree : x.regs degree = stageFieldDegree j) :
    ∃ y, ExecWithin W entryHornerCode x y (11 * stageFieldDegree j + 23) ∧
      y.regs result = stageWord j
        (entryStackValue j (x.mem (x.regs stackBase + x.regs dst)) * atPoint +
          (entryStackValue j (x.mem (x.regs stackBase + x.regs a)) +
            if selected then entryStackValue j (x.mem (x.regs stackBase + x.regs c)) else 0)) ∧
      y.mem = x.mem ∧
      ∀ i : Fin (r + 32), (i.val < 16 ∨ 32 ≤ i.val) → i ≠ tmp → i ≠ result → i ≠ tag →
        y.regs i = x.regs i := by
  let bank := entryFieldBank r (n := 9) (by decide)
  let capacity := 2 ^ stageFieldDegree j
  let acc := entryStackValue j (x.mem (x.regs stackBase + x.regs dst))
  let term := entryStackValue j (x.mem (x.regs stackBase + x.regs a))
  let base := entryStackValue j (x.mem (x.regs stackBase + x.regs c))
  have hcapPos : 0 < capacity := Nat.two_pow_pos _
  have hcap : Fits W capacity := Nat.pow_lt_pow_right (by decide) hW
  have hlow (v : ℕ) : Fits W (v % capacity) := (Nat.mod_lt _ hcapPos).trans hcap
  have hfield (v : StageField j) : Fits W (stageWord j v) := (stage_word_lt j v).trans hcap
  have hencode (v : ℕ) : stageWord j (entryStackValue j v) = v % capacity :=
    stage_word_stage_element j _ (Nat.mod_lt _ hcapPos)
  have hshift : 1 <<< stageFieldDegree j = capacity := by simp [capacity, Nat.shiftLeft_eq]
  have hAccFit := hlow (x.mem (x.regs stackBase + x.regs dst))
  unfold entryHornerCode
  wram_exec [hAddrD, hOne, hDegree, hshift, hcap, hAccFit]
  apply WP.name
  intro prep hprep
  have hp0 : (prep.comap bank).regs 0 = stageWord j acc := by
    dsimp only [acc]
    rw [hencode, hprep]
    rfl
  have hp1 : (prep.comap bank).regs 1 = stageWord j atPoint := by
    rw [hprep]
    exact hPoint
  have hp2 : (prep.comap bank).regs 2 = stageModulus j := by
    rw [hprep]
    exact hMod
  have hp3 : (prep.comap bank).regs 3 = stageFieldDegree j := by
    rw [hprep]
    rfl
  have hpKeep (i : Fin (r + 32)) (hi : i.val < 16 ∨ 32 ≤ i.val)
      (ht : i ≠ tmp) (hg : i ≠ tag) : prep.regs i = x.regs i := by
    rw [hprep]
    have hBank (k : Fin 9) : i ≠ bank k := fun e => entry_field_bank_ne (n := 9) (by decide) hi k e.symm
    rw [Data.set_regs_of_ne (hBank 3), Data.set_regs_of_ne (hBank 2), Data.set_regs_of_ne (hBank 1),
      Data.set_regs_of_ne (hBank 0), Data.set_regs_of_ne hg, Data.set_regs_of_ne (hBank 0),
      Data.set_regs_of_ne ht]
  obtain ⟨state, hcall, hstate, hkeep⟩ := ExecWithin.rename_post (entry_field_bank_injective r (by decide))
    (stage_word_mul_code_exec_within j hW acc atPoint hp0 hp1 hp2 hp3)
  apply WP.of_execWithin hcall
  have hsKeep (i : Fin (r + 32)) (hi : i.val < 16 ∨ 32 ≤ i.val)
      (ht : i ≠ tmp) (hg : i ≠ tag) : state.regs i = x.regs i :=
    (hkeep i (entry_field_bank_ne (by decide) hi)).trans (hpKeep i hi ht hg)
  have hsb : state.regs stackBase = x.regs stackBase := hsKeep _ (Or.inl (show 2 < 16 by decide))
    (by intro e; have : 2 = 15 := congrArg Fin.val e; omega)
    (by intro e; have : 2 = 4 := congrArg Fin.val e; omega)
  have hsa : state.regs a = x.regs a := hsKeep _ (Or.inl (show 6 < 16 by decide))
    (by intro e; have : 6 = 15 := congrArg Fin.val e; omega)
    (by intro e; have : 6 = 4 := congrArg Fin.val e; omega)
  have hsc : state.regs c = x.regs c := hsKeep _ (Or.inl (show 8 < 16 by decide))
    (by intro e; have : 8 = 15 := congrArg Fin.val e; omega)
    (by intro e; have : 8 = 4 := congrArg Fin.val e; omega)
  have hsSelect : state.regs b = selected.toNat := (hsKeep _ (Or.inl (show 7 < 16 by decide))
    (by intro e; have : 7 = 15 := congrArg Fin.val e; omega)
    (by intro e; have : 7 = 4 := congrArg Fin.val e; omega)).trans hSelect
  have hsOne : state.regs one = 1 := (hsKeep _ (Or.inl (show 12 < 16 by decide))
    (by intro e; have : 12 = 15 := congrArg Fin.val e; omega)
    (by intro e; have : 12 = 4 := congrArg Fin.val e; omega)).trans hOne
  have hsTag : state.regs tag = capacity := by
    rw [hkeep _ (entry_field_bank_ne (by decide) (Or.inl (show 4 < 16 by decide))), hprep]
    wram_simp [hOne, hDegree, hshift]
  have hsm : state.mem = x.mem := by
    have e := hstate.2.2.2
    change state.mem = prep.mem at e
    rw [e, hprep]
    rfl
  have hsProd : state.regs (bank 4) = stageWord j (acc * atPoint) := hstate.1
  dsimp only [bank] at hsProd
  have hCoeffFit : Fits W (x.mem (x.regs stackBase + x.regs a) % capacity) := hlow _
  have hBaseFit : Fits W (x.mem (x.regs stackBase + x.regs c) % capacity) := hlow _
  have hsum (includeBase : Bool) : stageWord j (acc * atPoint + (term + (if includeBase then base else 0))) =
      stageWord j (acc * atPoint) ^^^
        (if includeBase then stageWord j term ^^^ stageWord j base else stageWord j term) := by
    cases includeBase <;> simp [stage_word_add]
  have hTermBase : Fits W (stageWord j term ^^^ stageWord j base) := by
    rw [← stage_word_add]
    exact hfield _
  have hTotalTrue : Fits W (stageWord j (acc * atPoint) ^^^ (stageWord j term ^^^ stageWord j base)) :=
    (hsum true) ▸ hfield _
  have hTotalFalse : Fits W (stageWord j (acc * atPoint) ^^^ stageWord j term) :=
    (hsum false) ▸ hfield _
  have hTerm := (hencode (x.mem (x.regs stackBase + x.regs a))).symm
  have hBase := (hencode (x.mem (x.regs stackBase + x.regs c))).symm
  change x.mem (x.regs stackBase + x.regs a) % capacity = stageWord j term at hTerm
  change x.mem (x.regs stackBase + x.regs c) % capacity = stageWord j base at hBase
  cases selected
  · wram_exec [hsb, hsa, hsc, hsSelect, hsOne, hsTag, hsm, hsProd, hAddrA, hAddrC,
      hCoeffFit, hBaseFit, hTerm, hBase, hTotalFalse, Bool.toNat]
    wram_simp [hsb, hsa, hsSelect, hsOne, hsTag, hsm, hTerm]
    refine ⟨?_, ?_⟩
    · exact (hsum false).symm
    · intro i hi ht hr hg
      simp only [Data.set_regs_of_ne ht, Data.set_regs_of_ne hr, hsKeep i hi ht hg]
  · wram_exec [hsb, hsa, hsc, hsSelect, hsOne, hsTag, hsm, hsProd, hAddrA, hAddrC,
      hCoeffFit, hBaseFit, hTerm, hBase, hTermBase, hTotalTrue, Bool.toNat]
    wram_simp [hsb, hsa, hsc, hsSelect, hsOne, hsTag, hsm, hTerm, hBase]
    refine ⟨?_, ?_⟩
    · exact (hsum true).symm
    · intro i hi ht hr hg
      simp only [Data.set_regs_of_ne ht, Data.set_regs_of_ne hr, hsKeep i hi ht hg]

/-- Legal stack addresses, stages and oracle queries for an instruction. -/
def EntryInstruction.Valid {top : ℕ} (cap stackWords : ℕ) : EntryInstruction top → Prop
  | .query dst u => dst < stackWords ∧ u.card ≤ cap
  | .child dst stage point => dst < stackWords ∧ stage < top ∧ point < 2 ^ stageFieldDegree stage
  | .horner dst stage point _ => dst + 2 < stackWords ∧ stage ≤ top ∧ point < 2 ^ stageFieldDegree stage
  | .clear dst => dst < stackWords

theorem entry_instruction_destination_lt {top cap stackWords : ℕ} {ins : EntryInstruction top}
    (h : ins.Valid cap stackWords) : ins.destination < stackWords := by
  cases ins with
  | query => exact h.1
  | child => exact h.1
  | horner => exact (Nat.le_add_right _ 2).trans_lt h.1
  | clear => exact h

/-- Charge the oracle cost separately from the interpreter's arithmetic. -/
def EntryInstruction.queries {top : ℕ} : EntryInstruction top → ℕ
  | .query _ _ => 1
  | _ => 0

/-- An upper bound on reading, dispatching and executing one stream instruction,
including the loop guard and the store. -/
def entryInstructionCost (top : ℕ) : ℕ :=
  stageFieldDegree top * (11 * stageFieldDegree top + 14) + 64

theorem entry_comap_eq {r : ℕ} {a b : Data (r + 32)} (hm : b.mem = a.mem)
    (hr : ∀ i : Fin r, b.regs (entryOracleBank r i) = a.regs (entryOracleBank r i)) :
    b.comap (entryOracleBank r) = a.comap (entryOracleBank r) :=
  Data.ext (funext hr) hm

theorem entry_stack_value_fits {W top : ℕ} (hW : stageFieldDegree top < W)
    (y : StageEntries top) (s : ℕ → ℕ) (ins : EntryInstruction top) {cap stackWords : ℕ}
    (hi : ins.Valid cap stackWords) : Fits W (ins.value y s) := by
  have hfit {j : ℕ} (hj : j ≤ top) (x : StageField j) : Fits W (stageWord j x) :=
    (stage_word_lt j x).trans_le (Nat.pow_le_pow_right two_pos (by unfold stageFieldDegree at *; omega))
  cases ins with
  | query => exact hfit le_rfl _
  | child => exact hfit hi.2.1.le _
  | horner => exact hfit hi.2.1 _
  | clear => exact Nat.two_pow_pos _

theorem entry_dispatch_code_exec {r W top cap cost oracleBase oracleWords stack stackWords : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpec W cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (ins : EntryInstruction top) (hi : ins.Valid cap stackWords) (hW : stageFieldDegree top < W)
    (hstack : x.regs stackBase = stack) (hstackFit : Fits W (stack + stackWords))
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hzero : x.regs zero = 0) (hone : x.regs one = 1) (htwo : x.regs two = 2)
    (hheader : ∀ k, x.regs (entryHeaderReg r k) = ins.words k)
    (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecWithin W (entryDispatchCode oracle slots) x y
        (entryInstructionCost top - 20 + ins.queries * cost) ∧
      y.regs result = ins.value values (fun k => x.mem (stack + k)) ∧
      invariant (y.comap (entryOracleBank r)) ∧ FrameWords x y oracleBase oracleWords ∧
      ∀ i : Fin (r + 32), i.val < 16 → i ≠ tmp → i ≠ result → i ≠ tag → y.regs i = x.regs i := by
  have hTag := hheader (0 : Fin 8)
  have hDst := hheader (1 : Fin 8)
  have hA := hheader (2 : Fin 8)
  have hB := hheader (3 : Fin 8)
  have hC := hheader (4 : Fin 8)
  have hDegree := hheader (5 : Fin 8)
  have hMod := hheader (6 : Fin 8)
  have hPoint := hheader (7 : Fin 8)
  have hAddr (k : ℕ) (hk : k < stackWords) : Fits W (stack + k) := hstackFit.of_le (by omega)
  have hTop (j : ℕ) (hj : j ≤ top) : stageFieldDegree j ≤ stageFieldDegree top := by
    unfold stageFieldDegree
    omega
  unfold entryDispatchCode
  cases ins with
  | query d u =>
    have hcond : (Cond.eq tag zero).Holds x := hTag.trans hzero.symm
    obtain ⟨y, hy, hyRes, hyInv, hyMem, hyRegs⟩ := entry_query_code_exec h u hi.2 hx hA
    refine ⟨y, (ExecWithin.branch_pos (neg := _) hcond hy).mono ?_, hyRes, hyInv, hyMem,
      fun i hlt _ hr _ => hyRegs i (by omega) hr⟩
    simp only [EntryInstruction.queries, one_mul, entryInstructionCost]
    omega
  | child d j pointWord =>
    have hNotZero : ¬(Cond.eq tag zero).Holds x := by
      change x.regs tag = 1 at hTag
      change x.regs tag ≠ x.regs zero
      rw [hTag, hzero]
      decide
    have hIsOne : (Cond.eq tag one).Holds x := hTag.trans hone.symm
    have hAddr' : Fits W (x.regs stackBase + x.regs a) := by
      rw [hstack, show x.regs a = d from hA]
      exact hAddr d hi.1
    have hWord' : Fits W (x.mem (x.regs stackBase + x.regs a)) := by
      rw [hstack, show x.regs a = d from hA]
      exact hmemFit d hi.1
    have hdegree := hTop j hi.2.1.le
    have hcount := hTop (j + 1) hi.2.1
    have hCountFit : Fits W (stageFieldDegree (j + 1)) :=
      (hcount.trans_lt hW).trans Nat.lt_two_pow_self
    have hpoint' : x.regs point = stageWord j (stageElement j pointWord) :=
      hPoint.trans (stage_word_stage_element j pointWord hi.2.2).symm
    obtain ⟨y, hy, hyVal, hyMem, hyRegs⟩ := entry_child_code_exec (stageElement j pointWord)
      (hdegree.trans_lt hW) hAddr' hWord' hB hCountFit hpoint' hMod hDegree
    have hprod := Nat.mul_le_mul hcount (show 11 * stageFieldDegree j + 14 ≤ 11 * stageFieldDegree top + 14 by omega)
    refine ⟨y, (ExecWithin.branch_neg (pos := _) hNotZero
        (ExecWithin.branch_pos (neg := _) hIsOne hy)).mono ?_, ?_, ?_,
      fun p _ => congrFun hyMem p, fun i hlt ht hr _ => hyRegs i (Or.inl hlt) ht hr⟩
    · simp only [EntryInstruction.queries, zero_mul, Nat.add_zero, entryInstructionCost]
      omega
    · rw [hyVal, hstack, show x.regs a = d from hA]
      rfl
    · rw [entry_comap_eq hyMem (fun i => hyRegs _ (Or.inr (Nat.le_add_right _ _))
        (entry_oracle_bank_ne (show 15 < 32 by decide) i)
        (entry_oracle_bank_ne (show 3 < 32 by decide) i))]
      exact hx
  | horner d j pointWord select =>
    change x.regs tag = 2 at hTag
    have hNotZero : ¬(Cond.eq tag zero).Holds x := by
      change x.regs tag ≠ x.regs zero
      rw [hTag, hzero]
      decide
    have hNotOne : ¬(Cond.eq tag one).Holds x := by
      change x.regs tag ≠ x.regs one
      rw [hTag, hone]
      decide
    have hIsTwo : (Cond.eq tag two).Holds x := hTag.trans htwo.symm
    have hD' : Fits W (x.regs stackBase + x.regs dst) := by
      rw [hstack, show x.regs dst = d from hDst]
      exact hAddr d (by have := hi.1; omega)
    have hA' : Fits W (x.regs stackBase + x.regs a) := by
      rw [hstack, show x.regs a = d + 2 from hA]
      exact hAddr _ hi.1
    have hC' : Fits W (x.regs stackBase + x.regs c) := by
      rw [hstack, show x.regs c = d + 1 from hC]
      exact hAddr _ (by have := hi.1; omega)
    have hdegree := hTop j hi.2.1
    have hpoint' : x.regs point = stageWord j (stageElement j pointWord) :=
      hPoint.trans (stage_word_stage_element j pointWord hi.2.2).symm
    obtain ⟨y, hy, hyVal, hyMem, hyRegs⟩ := entry_horner_code_exec (stageElement j pointWord)
      select (hdegree.trans_lt hW) hD' hA' hC' hB hone hpoint' hMod hDegree
    have hProd : 11 * stageFieldDegree top + 14 ≤
        stageFieldDegree top * (11 * stageFieldDegree top + 14) :=
      Nat.le_mul_of_pos_left _ (by unfold stageFieldDegree; omega)
    refine ⟨y, (ExecWithin.branch_neg (pos := _) hNotZero (ExecWithin.branch_neg (pos := _) hNotOne
        (ExecWithin.branch_pos (neg := _) hIsTwo hy))).mono ?_, ?_, ?_,
      fun p _ => congrFun hyMem p, fun i hlt ht hr hg => hyRegs i (Or.inl hlt) ht hr hg⟩
    · simp only [EntryInstruction.queries, zero_mul, Nat.add_zero, entryInstructionCost]
      omega
    · rw [hyVal, hstack, show x.regs dst = d from hDst, show x.regs a = d + 2 from hA,
        show x.regs c = d + 1 from hC]
      rfl
    · rw [entry_comap_eq hyMem (fun i => hyRegs _ (Or.inr (Nat.le_add_right _ _))
        (entry_oracle_bank_ne (show 15 < 32 by decide) i)
        (entry_oracle_bank_ne (show 3 < 32 by decide) i)
        (entry_oracle_bank_ne (show 4 < 32 by decide) i))]
      exact hx
  | clear d =>
    change x.regs tag = 3 at hTag
    have hne (k : Fin (r + 32)) (h : x.regs k < 3) : ¬(Cond.eq tag k).Holds x := by
      change x.regs tag ≠ x.regs k
      omega
    refine ⟨x.set result 0, (ExecWithin.branch_neg (pos := _) (hne zero (hzero.symm ▸ (by decide : 0 < 3)))
      (ExecWithin.branch_neg (pos := _) (hne one (hone.symm ▸ (by decide : 1 < 3)))
        (ExecWithin.branch_neg (pos := _) (hne two (htwo.symm ▸ (by decide : 2 < 3)))
          (ExecWithin.const (Nat.two_pow_pos _))))).mono ?_, rfl, ?_, fun _ _ => rfl,
       fun i _ _ hr _ => Data.set_regs_of_ne hr _⟩
    · simp only [EntryInstruction.queries, zero_mul, Nat.add_zero, entryInstructionCost]
      omega
    · rwa [Data.comap_set_of_forall_ne _ _ _ (entry_oracle_bank_ne (show 3 < 32 by decide))]

/-- Outside both scratch regions, the entry interpreter preserves every memory word. -/
def EntryFrame {r : ℕ} (stack stackWords oracleBase oracleWords : ℕ) (x y : Data r) : Prop :=
  ∀ p, OutsideWords stack stackWords p → OutsideWords oracleBase oracleWords p → y.mem p = x.mem p

def entryStack {r : ℕ} (stack stackWords : ℕ) (x : Data r) (k : ℕ) : ℕ :=
  if k < stackWords then x.mem (stack + k) else 0

theorem entry_value_stack {r top cap stack stackWords : ℕ} (values : StageEntries top)
    (state : Data r) (ins : EntryInstruction top) (hi : ins.Valid cap stackWords) :
    ins.value values (entryStack stack stackWords state) = ins.value values (fun k => state.mem (stack + k)) := by
  cases ins with
  | query => rfl
  | clear => rfl
  | child d j pointWord => simp only [EntryInstruction.value, entryStack, ite_eq_left hi.1]
  | horner d j pointWord selected =>
    have h2 := hi.1
    have h1 : d + 1 < stackWords := by omega
    have h0 : d < stackWords := by omega
    simp only [EntryInstruction.value, entryStack, ite_eq_left h0, ite_eq_left h1, ite_eq_left h2]

structure EntryLoopRegisters {r : ℕ} (x : Data (r + 32)) (pc finish stack : ℕ) : Prop where
  pc_eq : x.regs cursor = pc
  end_eq : x.regs streamEnd = finish
  stack_eq : x.regs stackBase = stack
  one_eq : x.regs one = 1
  zero_eq : x.regs zero = 0
  two_eq : x.regs two = 2

theorem entry_instruction_code_exec {r W top cap cost oracleBase oracleWords stack stackWords pc finish : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpec W cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (ins : EntryInstruction top) (hi : ins.Valid cap stackWords) (hW : stageFieldDegree top < W)
    (hr : EntryLoopRegisters x pc finish stack) (hpc : Fits W (pc + 8))
    (hstackFit : Fits W (stack + stackWords)) (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hwords : ∀ k : Fin 8, x.mem (pc + k.val) = ins.words k)
    (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecWithin W (entryInstructionCode oracle slots) x y
      (entryInstructionCost top + ins.queries * cost - 2) ∧
      EntryLoopRegisters y (pc + 8) finish stack ∧ invariant (y.comap (entryOracleBank r)) ∧
      entryStack stack stackWords y = ins.step values (entryStack stack stackWords x) ∧
      (∀ k < stackWords, Fits W (y.mem (stack + k))) ∧
      EntryFrame stack stackWords oracleBase oracleWords x y := by
  obtain ⟨reading, heRead, hpc', hheader, hreadRegs, hReadMem⟩ := entry_read_code_exec ins.words hr.one_eq
    (by rwa [hr.pc_eq]) (by simpa only [hr.pc_eq] using hwords)
  have hreadInv : invariant (reading.comap (entryOracleBank r)) := by
    rw [entry_comap_eq hReadMem (fun k => hreadRegs _ (Or.inr (show 12 ≤ 32 + k.val by omega)))]
    exact hx
  have hstack' := (hreadRegs stackBase (Or.inl (show 2 ∈ ({1, 2} : Finset ℕ) by decide))).trans hr.stack_eq
  have hone' := (hreadRegs one (Or.inr (show 12 ≤ 12 by decide))).trans hr.one_eq
  have hzero' := (hreadRegs zero (Or.inr (show 12 ≤ 13 by decide))).trans hr.zero_eq
  have htwo' := (hreadRegs two (Or.inr (show 12 ≤ 14 by decide))).trans hr.two_eq
  obtain ⟨z, hz, hval, hinv, hzMem, hzRegs⟩ := entry_dispatch_code_exec h ins hi hW hstack' hstackFit
    (by simpa only [hReadMem] using hmemFit) hzero' hone' htwo' hheader hreadInv
  have hzStack : z.regs stackBase = stack := by
    rw [hzRegs _ (show 2 < 16 by decide) (by intro e; have : 2 = 15 := congrArg Fin.val e; omega)
      (by intro e; have : 2 = 3 := congrArg Fin.val e; omega)
      (by intro e; have : 2 = 4 := congrArg Fin.val e; omega), hstack']
  have hzDst : z.regs dst = ins.destination := by
    have hdst := hheader 1
    rw [hzRegs _ (show 5 < 16 by decide) (by intro e; have : 5 = 15 := congrArg Fin.val e; omega)
      (by intro e; have : 5 = 3 := congrArg Fin.val e; omega)
      (by intro e; have : 5 = 4 := congrArg Fin.val e; omega)]
    cases ins <;> exact hdst
  have hd := entry_instruction_destination_lt hi
  let addr := stack + ins.destination
  let value := ins.value values (entryStack stack stackWords x)
  have haddr : Fits W addr := hstackFit.of_le (Nat.add_le_add_left hd.le _)
  have hvfit : Fits W value := entry_stack_value_fits hW values _ ins hi
  have hvEq : z.regs result = value := by
    dsimp only [value]
    rw [entry_value_stack values x ins hi, hval, hReadMem]
  let final := (z.set tmp addr).write addr value
  have heStore : ExecWithin W entryStoreCode z final 2 := by
    unfold entryStoreCode
    have hAddress : BinOp.add.eval (z.regs stackBase) (z.regs dst) = addr := by
      change z.regs stackBase + z.regs dst = addr
      rw [hzStack, hzDst]
    have hop : ExecWithin W (.op (.bin .add tmp stackBase dst)) z (z.set tmp addr) 1 := by
      have e := ExecWithin.bin (d := tmp) (hAddress.symm ▸ haddr)
      change ExecWithin W (.op (.bin .add tmp stackBase dst)) z
        (z.set tmp (z.regs stackBase + z.regs dst)) 1 at e
      rwa [hzStack, hzDst] at e
    have hv : (z.set tmp addr).regs result = value :=
      (Data.set_regs_of_ne (by intro e; have : 3 = 15 := congrArg Fin.val e; omega) addr).trans hvEq
    have ha : (z.set tmp addr).regs tmp = addr := Data.set_regs_self _ _ _
    have hs : ExecWithin (B := Basis.standard) W (.op (.store tmp result)) (z.set tmp addr) final 1 := by
      simpa only [final, hv, ha] using
        (ExecWithin.store (B := Basis.standard) (w := W) (x := z.set tmp addr) (a := tmp) (s := result))
    exact hop.seq hs
  have hprotected (i : Fin (r + 32)) (hlt : i.val < 16) (ht : i ≠ tmp) (hr : i ≠ result) (hg : i ≠ tag) :
      final.regs i = reading.regs i :=
    (Data.set_regs_of_ne ht addr).trans (hzRegs i hlt ht hr hg)
  have hkeep (i : Fin (r + 32)) (hl : i.val = 1 ∨ i.val = 2 ∨ 12 ≤ i.val ∧ i.val < 15) :
      final.regs i = x.regs i := by
    have ht : i ≠ tmp := fun e => by have : i.val = 15 := congrArg Fin.val e; omega
    have hres : i ≠ result := fun e => by have : i.val = 3 := congrArg Fin.val e; omega
    have hg : i ≠ tag := fun e => by have : i.val = 4 := congrArg Fin.val e; omega
    apply (hprotected i (by omega) ht hres hg).trans
    apply hreadRegs
    simpa only [Finset.mem_insert, Finset.mem_singleton] using (show (i.val = 1 ∨ i.val = 2) ∨ 12 ≤ i.val by omega)
  have hmem (k : ℕ) (ho : OutsideWords oracleBase oracleWords k) : z.mem k = x.mem k :=
    (hzMem k ho).trans (congrFun hReadMem k)
  refine ⟨final, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold entryInstructionCode
    exact (heRead.seq (hz.seq heStore)).mono (by unfold entryInstructionCost; omega)
  · exact (hprotected cursor (show 0 < 16 by decide)
      (by intro e; have : 0 = 15 := congrArg Fin.val e; omega)
      (by intro e; have : 0 = 3 := congrArg Fin.val e; omega)
      (by intro e; have : 0 = 4 := congrArg Fin.val e; omega)).trans (hpc'.trans (by rw [hr.pc_eq]))
  · exact (hkeep streamEnd (Or.inl rfl)).trans hr.end_eq
  · exact (hkeep stackBase (Or.inr (Or.inl rfl))).trans hr.stack_eq
  · exact (hkeep one (show 12 = 1 ∨ 12 = 2 ∨ 12 ≤ 12 ∧ 12 < 15 by decide)).trans hr.one_eq
  · exact (hkeep zero (show 13 = 1 ∨ 13 = 2 ∨ 12 ≤ 13 ∧ 13 < 15 by decide)).trans hr.zero_eq
  · exact (hkeep two (show 14 = 1 ∨ 14 = 2 ∨ 12 ≤ 14 ∧ 14 < 15 by decide)).trans hr.two_eq
  · have hc := (Data.comap_set_of_forall_ne z tmp addr (entry_oracle_bank_ne (show 15 < 32 by decide)))
    have hwrite : final.comap (entryOracleBank r) = (z.comap (entryOracleBank r)).write addr value := by
      apply Data.ext
      · change ((z.set tmp addr).comap (entryOracleBank r)).regs = (z.comap (entryOracleBank r)).regs
        exact congrArg Data.regs hc
      · rfl
    rw [hwrite]
    exact h.store _ hinv (Nat.le_add_right _ _) (Nat.add_lt_add_left hd _) hvfit
  · funext k
    by_cases he : k = ins.destination
    · subst k
      simp only [entryStack, ite_eq_left hd, final, addr, Data.write_mem_self, EntryInstruction.step,
        Function.update_self, value]
    · rw [EntryInstruction.step, Function.update_of_ne he]
      by_cases hk : k < stackWords
      · simp only [entryStack, ite_eq_left hk, final, addr,
          Data.write_mem_of_ne (fun e => he (Nat.add_left_cancel e)), Data.set_mem]
        exact hmem _ (outside_words_of_disjoint hsep hk)
      · simp only [entryStack, ite_eq_right hk]
  · intro k hk
    by_cases he : k = ins.destination
    · subst k
      simpa only [final, addr, Data.write_mem_self] using hvfit
    · simp only [final, addr, Data.write_mem_of_ne (fun e => he (Nat.add_left_cancel e)), Data.set_mem]
      rw [hmem _ (outside_words_of_disjoint hsep hk)]
      exact hmemFit k hk
  · intro p hp hpo
    exact (frame_words_of_write (x := z.set tmp addr) (val := value) hd p hp).trans (hmem p hpo)

/-- Number of calls made by the stream. -/
def entryStreamQueries {top : ℕ} : List (EntryInstruction top) → ℕ
  | [] => 0
  | ins :: tail => ins.queries + entryStreamQueries tail

private theorem entry_stream_queries_append {top : ℕ} (a b : List (EntryInstruction top)) :
    entryStreamQueries (a ++ b) = entryStreamQueries a + entryStreamQueries b := by
  induction a with
  | nil => simp [entryStreamQueries]
  | cons ins tail ih => simp only [List.cons_append, entryStreamQueries, ih, Nat.add_assoc]

/-- Read-only, eight-word records for an instruction list. -/
def EntryStreamAt {r top : ℕ} (x : Data r) (pc : ℕ) (stream : List (EntryInstruction top)) : Prop :=
  ∀ (i : Fin stream.length) (k : Fin 8), x.mem (pc + 8 * i.val + k.val) = (stream.get i).words k

theorem entry_loop_exec {r W top cap cost oracleBase oracleWords stack stackWords pc : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpec W cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (stream : List (EntryInstruction top)) (hvalid : ∀ ins ∈ stream, ins.Valid cap stackWords)
    (hW : stageFieldDegree top < W)
    (hr : EntryLoopRegisters x pc (pc + 8 * stream.length) stack)
    (hpcFit : Fits W (pc + 8 * stream.length)) (hstackFit : Fits W (stack + stackWords))
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hsepStack : DisjointWords stack stackWords pc (8 * stream.length))
    (hsepOracle : DisjointWords oracleBase oracleWords pc (8 * stream.length))
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hsource : EntryStreamAt x pc stream) (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecWithin W (.loop (.lt cursor streamEnd) (entryInstructionCode oracle slots)) x y
      (stream.length * entryInstructionCost top + entryStreamQueries stream * cost + 2) ∧
      y.regs stackBase = stack ∧ invariant (y.comap (entryOracleBank r)) ∧
      entryStack stack stackWords y = entryStreamEval values stream (entryStack stack stackWords x) ∧
      EntryFrame stack stackWords oracleBase oracleWords x y := by
  induction stream generalizing pc x with
  | nil =>
    have hstop : ¬(Cond.lt cursor streamEnd).Holds x := by
      simp only [Cond.holds_lt, hr.pc_eq, hr.end_eq, List.length_nil, Nat.mul_zero, Nat.add_zero, lt_self_iff_false,
        not_false_eq_true]
    refine ⟨x, ?_, hr.stack_eq, hx, rfl, fun _ _ _ => rfl⟩
    simpa only [List.length_nil, entryStreamQueries, Nat.zero_mul, Nat.zero_add] using
      (ExecWithin.loop_exit (B := Basis.standard) (body := entryInstructionCode oracle slots) (w := W) hstop)
  | cons ins tail ih =>
    have haddr : pc + 8 + 8 * tail.length = pc + 8 * (ins :: tail).length := by
      rw [List.length_cons, Nat.mul_succ]
      omega
    have hrun : (Cond.lt cursor streamEnd).Holds x := by
      rw [Cond.holds_lt, hr.pc_eq, hr.end_eq, ← haddr]
      omega
    have hword (k : Fin 8) : x.mem (pc + k.val) = ins.words k := by
      exact hsource ⟨0, by simp⟩ k
    obtain ⟨z, hz, hzr, hzi, hzs, hzf, hframe⟩ := entry_instruction_code_exec h ins
      (hvalid _ (List.mem_cons_self ..)) hW hr (hpcFit.of_le (by omega)) hstackFit hsep hmemFit hword hx
    have hNextAddr : ∀ (i : Fin tail.length) (k : Fin 8),
        8 * (i.val + 1) + k.val < 8 * (ins :: tail).length := by
      intro i k
      have := i.isLt
      have := k.isLt
      simp only [List.length_cons]
      omega
    have htail : EntryStreamAt z (pc + 8) tail := by
      intro i k
      have he : pc + 8 + 8 * i.val + k.val = pc + (8 * (i.val + 1) + k.val) := by omega
      rw [he, hframe _ (outside_words_of_disjoint hsepStack (hNextAddr i k))
        (outside_words_of_disjoint hsepOracle (hNextAddr i k))]
      have hword' := hsource i.succ k
      simp only [Fin.val_succ] at hword'
      rw [← Nat.add_assoc] 
      exact hword'
    have htailSep {base words : ℕ} (hd : DisjointWords base words pc (8 * (ins :: tail).length)) :
        DisjointWords base words (pc + 8) (8 * tail.length) := by
      unfold DisjointWords at *
      omega
    obtain ⟨y, hy, hyStack, hyInv, hyEval, hyFrame⟩ := ih
      (fun k hk => hvalid k (List.mem_cons_of_mem _ hk)) (haddr.symm ▸ hzr) (haddr.symm ▸ hpcFit)
      (htailSep hsepStack) (htailSep hsepOracle) hzf htail hzi
    refine ⟨y, (ExecWithin.loop_iter hrun hz hy).mono ?_, hyStack, hyInv, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul, entryStreamQueries, Nat.add_mul]
      unfold entryInstructionCost
      omega
    · rw [hyEval, hzs, entry_stream_eval_cons]
    · intro p hp hpo
      exact (hyFrame p hp hpo).trans (hframe p hp hpo)

/-- Stream evaluator correctness, with one charge per oracle call. The stream, stack and
oracle scratch ranges are disjoint. The initial scratch stack contains fitting words. -/
theorem entry_interpreter_exec {r W top cap cost oracleBase oracleWords stack stackWords pc : ℕ}
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r} {values : StageEntries top}
    {invariant : Data r → Prop} {x : Data (r + 32)}
    (h : EntryOracleSpec W cap cost oracleBase oracleWords stack stackWords oracle slots values invariant)
    (stream : List (EntryInstruction top)) (hvalid : ∀ ins ∈ stream, ins.Valid cap stackWords)
    (hW : stageFieldDegree top < W) (hstackPos : 0 < stackWords)
    (hpc : x.regs cursor = pc) (hEnd : x.regs streamEnd = pc + 8 * stream.length)
    (hstack : x.regs stackBase = stack)
    (hpcFit : Fits W (pc + 8 * stream.length)) (hstackFit : Fits W (stack + stackWords))
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hsepStack : DisjointWords stack stackWords pc (8 * stream.length))
    (hsepOracle : DisjointWords oracleBase oracleWords pc (8 * stream.length))
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hsource : EntryStreamAt x pc stream) (hx : invariant (x.comap (entryOracleBank r))) :
    ∃ y, ExecWithin W (entryInterpreterCode oracle slots) x y
        (stream.length * entryInstructionCost top + entryStreamQueries stream * cost + 6) ∧
      y.regs result = entryStreamEval values stream (entryStack stack stackWords x) 0 ∧
      invariant (y.comap (entryOracleBank r)) ∧ EntryFrame stack stackWords oracleBase oracleWords x y := by
  have hconst0 : Fits W 0 := Nat.two_pow_pos _
  have hconst1 : Fits W 1 := Nat.one_lt_two_pow (by unfold stageFieldDegree at hW; omega)
  have hconst2 : Fits W 2 := by
    have hm : 1 < W := by unfold stageFieldDegree at hW; omega
    change 2 ^ 1 < 2 ^ W
    exact Nat.pow_lt_pow_right (by decide) hm
  unfold entryInterpreterCode
  wram_exec [hconst0, hconst1, hconst2]
  apply WP.name
  intro setup hsetup
  have hsMem : setup.mem = x.mem := by rw [hsetup]; rfl
  have hsRegs : EntryLoopRegisters setup pc (pc + 8 * stream.length) stack := by
    rw [hsetup]
    exact ⟨hpc, hEnd, hstack, rfl, rfl, rfl⟩
  have hsInv : invariant (setup.comap (entryOracleBank r)) := by
    rw [entry_comap_eq hsMem (fun k => ?_)]
    · exact hx
    · rw [hsetup, Data.set_regs_of_ne (entry_oracle_bank_ne (show 14 < 32 by decide) k),
        Data.set_regs_of_ne (entry_oracle_bank_ne (show 12 < 32 by decide) k),
        Data.set_regs_of_ne (entry_oracle_bank_ne (show 13 < 32 by decide) k)]
  obtain ⟨z, hz, hzs, hzi, hze, hzf⟩ := entry_loop_exec h stream hvalid hW hsRegs hpcFit hstackFit hsep
    hsepStack hsepOracle (by simpa only [hsMem] using hmemFit) (by simpa only [EntryStreamAt, hsMem] using hsource) hsInv
  apply WP.of_execWithin hz
  wram_exec
  have hstackInput : entryStack stack stackWords setup = entryStack stack stackWords x := by
    funext k
    simp only [entryStack, hsMem]
  have hstackEval : z.mem stack = entryStreamEval values stream (entryStack stack stackWords x) 0 := by
    have e := congrFun hze 0
    rw [hstackInput] at e
    simpa only [entryStack, ite_eq_left hstackPos, Nat.add_zero, hsMem] using e
  wram_simp [hzs, hstackEval]
  refine ⟨?_, ?_⟩
  · rwa [Data.comap_set_of_forall_ne _ _ _ (entry_oracle_bank_ne (show 3 < 32 by decide))]
  · intro p hp hpo
    exact (hzf p hp hpo).trans (congrFun hsMem p)

/-- The maximum number of non-query nodes on a branch of the entry plan. -/
noncomputable def entryPlanDepth {top stage : ℕ} (plan : EntryPlan top stage) : ℕ :=
  EntryPlan.rec (motive := fun _ _ => ℕ) (fun _ => 0)
    (fun {_ m} _ _ _ _ base terms => max base ((Finset.univ : Finset (Fin m)).sup terms) + 1)
    (fun {_} _ _ src => src + 1) plan

private theorem entry_plan_stage_le {top stage : ℕ} (plan : EntryPlan top stage) : stage ≤ top := by
  induction plan with
  | query => exact le_rfl
  | lower _ _ _ _ hb _ => exact hb
  | child _ _ h => exact (Nat.le_succ _).trans h

private theorem entry_plan_calls_pos {top stage : ℕ} (plan : EntryPlan top stage) : 0 < plan.calls := by
  induction plan with
  | query => exact Nat.zero_lt_one
  | lower _ _ _ _ hb _ => exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)
  | child _ _ h => exact h

/-- The stream uses two spare stack slots per level and makes only the plan's allowed queries. -/
theorem entry_stream_valid {top stage stackWords cap : ℕ} (plan : EntryPlan top stage)
    (dst : ℕ) (hsize : dst + 2 * entryPlanDepth plan + 1 ≤ stackWords) (hq : plan.queriesAtMost cap) :
    ∀ ins ∈ entryStream plan dst, ins.Valid cap stackWords := by
  induction plan generalizing dst with
  | query u =>
    intro ins hi
    simp only [entryStream, List.mem_singleton] at hi
    subst ins
    exact ⟨by change dst + 2 * 0 + 1 ≤ stackWords at hsize; omega, hq⟩
  | child point src ih =>
    intro ins hi
    simp only [entryStream, List.mem_append, List.mem_singleton] at hi
    change dst + 2 * (entryPlanDepth src + 1) + 1 ≤ stackWords at hsize
    rcases hi with he | rfl
    · exact ih dst (by omega) hq ins he
    · exact ⟨by omega, entry_plan_stage_le src, stage_word_lt _ _⟩
  | @lower stage m point selected base terms ihBase ihTerms =>
    intro ins hi
    let height := max (entryPlanDepth base) ((Finset.univ : Finset (Fin m)).sup fun i => entryPlanDepth (terms i))
    change dst + 2 * (height + 1) + 1 ≤ stackWords at hsize
    have hb : entryPlanDepth base ≤ height := le_max_left _ _
    have ht (i : Fin m) : entryPlanDepth (terms i) ≤ height :=
      (Finset.le_sup (f := fun k => entryPlanDepth (terms k)) (Finset.mem_univ i)).trans (le_max_right _ _)
    simp only [entryStream, List.mem_append, List.mem_singleton, List.mem_flatMap] at hi
    rcases hi with (h | rfl) | ⟨i, _, h | rfl⟩
    · exact ihBase _ (by omega) hq.1 ins h
    · change dst < stackWords
      omega
    · exact ihTerms i _ (by have := ht i; omega) (hq.2 i) ins h
    · exact ⟨by omega, entry_plan_stage_le base, stage_word_lt _ _⟩

private theorem sum_reverse_finRange {m : ℕ} (f : Fin m → ℕ) :
    ((List.finRange m).reverse.map f).sum = ∑ i, f i := by
  rw [List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn]

private theorem entry_stream_queries_flatMap {top : ℕ} {α : Type*}
    (indices : List α) (f : α → List (EntryInstruction top)) :
    entryStreamQueries (indices.flatMap f) = (indices.map fun i => entryStreamQueries (f i)).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.flatMap_cons, entry_stream_queries_append, ih, List.map_cons, List.sum_cons]

/-- Compiling the plan calls the oracle exactly once per query node. -/
theorem entry_stream_queries {top stage : ℕ} (plan : EntryPlan top stage) (dst : ℕ) :
    entryStreamQueries (entryStream plan dst) = plan.calls := by
  induction plan generalizing dst with
  | query => rfl
  | child point src ih =>
    simp only [entryStream, entry_stream_queries_append, entryStreamQueries, EntryInstruction.queries,
      Nat.add_zero]
    exact ih dst
  | @lower stage m point selected base terms ihBase ihTerms =>
    simp only [entryStream, entry_stream_queries_append, entry_stream_queries_flatMap,
      entryStreamQueries, EntryInstruction.queries, Nat.add_zero, sum_reverse_finRange]
    change entryStreamQueries (entryStream base (dst + 1)) +
      ∑ i, entryStreamQueries (entryStream (terms i) (dst + 2)) = base.calls + ∑ i, (terms i).calls
    simp only [ihBase, ihTerms]

private theorem list_length_flatMap_eq_sum {α β : Type*} (indices : List α) (f : α → List β) :
    (indices.flatMap f).length = (indices.map fun i => (f i).length).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih => simp only [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]

/-- There is at most one instruction per depth level per oracle call. The lowered sum
distributes one accumulation instruction to each of its terms. -/
theorem entry_stream_length_le {top stage : ℕ} (plan : EntryPlan top stage) (dst : ℕ) :
    (entryStream plan dst).length ≤ (entryPlanDepth plan + 1) * plan.calls := by
  induction plan generalizing dst with
  | query => exact le_rfl
  | child point src ih =>
    have hc := entry_plan_calls_pos src
    change ((entryStream src dst) ++ [_]).length ≤ ((entryPlanDepth src + 1) + 1) * src.calls
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (ih dst) hc
  | @lower stage m point selected base terms ihBase ihTerms =>
    let height := max (entryPlanDepth base) ((Finset.univ : Finset (Fin m)).sup fun i => entryPlanDepth (terms i))
    have hb : entryPlanDepth base ≤ height := le_max_left _ _
    have ht (i : Fin m) : entryPlanDepth (terms i) ≤ height :=
      (Finset.le_sup (f := fun k => entryPlanDepth (terms k)) (Finset.mem_univ i)).trans (le_max_right _ _)
    have hb' : (entryStream base (dst + 1)).length + 1 ≤ ((height + 1) + 1) * base.calls := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ((ihBase _).trans (Nat.mul_le_mul_right _ (by omega))) (entry_plan_calls_pos base)
    have ht' (i : Fin m) : (entryStream (terms i) (dst + 2)).length + 1 ≤
        ((height + 1) + 1) * (terms i).calls := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ((ihTerms i _).trans (Nat.mul_le_mul_right _ (by have := ht i; omega)))
        (entry_plan_calls_pos (terms i))
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => ht' i)
    change ((entryStream base (dst + 1) ++ [EntryInstruction.clear dst]) ++
      ((List.finRange m).reverse.flatMap fun i => entryStream (terms i) (dst + 2) ++
        [EntryInstruction.horner dst stage (stageWord stage point) (selected i)])).length ≤
      ((height + 1) + 1) * (base.calls + ∑ i : Fin m, (terms i).calls)
    simp only [List.length_append, List.length_singleton, list_length_flatMap_eq_sum, sum_reverse_finRange,
      Nat.mul_add, Finset.mul_sum]
    exact Nat.add_le_add hb' hs

private theorem entry_stage_plan_depth_le {top j B : ℕ} (stage : TruncationStage j)
    (β : Fin stage.expansion.count)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hp : ∀ u, entryPlanDepth (prior u) ≤ B) (u : Finset (Fin (lagrangeWidth (j + 1)))) :
    entryPlanDepth (stagePlan stage β prior u) ≤ B + j := by
  let trace := (stage.expansionTrace.label β).val
  have h (steps : List (Fin j)) (v : Finset (Fin (lagrangeWidth (j + 1)))) :
      entryPlanDepth (steps.foldr (applyLowering trace) prior v) ≤ B + steps.length := by
    induction steps generalizing v with
    | nil => exact hp v
    | cons k steps ih =>
      cases hs : trace.choice k with
      | none =>
        simp only [List.foldr_cons, applyLowering, hs, List.length_cons]
        exact (ih v).trans (by omega)
      | some sx =>
        obtain ⟨s, point⟩ := sx
        simp only [List.foldr_cons, applyLowering, hs, entryPlanDepth, List.length_cons]
        rw [← Nat.add_assoc]
        apply Nat.add_le_add_right _ 1
        exact max_le (ih v) (Finset.sup_le fun i _ => ih _)
  have h' := h (List.finRange j) u
  rw [List.length_finRange] at h'
  unfold stagePlan
  exact h'

private theorem entry_child_plan_depth_le {top j B : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (right : Bool)
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hp : ∀ u, entryPlanDepth (prior u) ≤ B) (u : Finset (Fin (lagrangeWidth j))) :
    entryPlanDepth (childPlan stage ρ right prior u) ≤ B + j + 1 := by
  unfold childPlan
  exact Nat.add_le_add_right (entry_stage_plan_depth_le stage _ prior hp _) 1

/-- The stream stack grows by at most two slots per child or lowering along one branch. -/
theorem entry_terminal_plan_depth_le {top jStar B : ℕ} (depth : ℕ)
    {stages : TruncationStages jStar depth} (trace : TruncationTrace jStar depth stages)
    (ν : Fin (2 ^ depth))
    (prior : Finset (Fin (lagrangeWidth (jStar + depth))) → EntryPlan top (jStar + depth))
    (hp : ∀ u, entryPlanDepth (prior u) ≤ B) (u : Finset (Fin (lagrangeWidth jStar))) :
    entryPlanDepth (terminalPlan depth trace ν prior u) ≤ B + depth + loweringCount jStar depth := by
  induction depth generalizing B with
  | zero => simpa only [terminalPlan, loweringCount, Nat.add_zero] using hp u
  | succ depth ih =>
    rcases stages with ⟨stage, earlier⟩
    rcases trace with ⟨ρ, left, right⟩
    rcases hν : splitTerminalIndex depth ν with ⟨side, childIndex⟩
    simp only [terminalPlan, hν, loweringCount]
    exact (ih (if side then right else left) childIndex _
      (fun v => entry_child_plan_depth_le stage ρ side prior hp v)).trans (by omega)

/-- Evaluate a compiled path coordinate. The stack needs two scratch slots per branch
level, plus the result slot. The call count is bounded using `calls_terminalPlan_query_le`,
and the oracle is used only within `queriesAtMost_terminalPlan_query`. -/
theorem entry_path_plan_interpreter_exec {r W j jStar cost oracleBase oracleWords stack stackWords pc : ℕ}
    {labels : TruncationLabels j jStar} (construction : TruncationConstruction labels)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar)))
    {oracle : Code Basis.standard r} {slots : EntryOracleRegs r}
    {values : StageEntries (jStar + (j - jStar))} {invariant : Data r → Prop} {x : Data (r + 32)}
    (hjStar : 1 ≤ jStar) (hu : u.card ≤ lagrangeQueryCap jStar)
    (h : EntryOracleSpec W (2 * (jStar + (j - jStar)) ^ 2) cost oracleBase oracleWords stack stackWords
      oracle slots values invariant)
    (hW : stageFieldDegree (jStar + (j - jStar)) < W)
    (hsize : 2 * ((j - jStar) + loweringCount jStar (j - jStar)) + 1 ≤ stackWords)
    (hpc : x.regs cursor = pc) (hStack : x.regs stackBase = stack)
    (hStackFit : Fits W (stack + stackWords))
    (hsep : DisjointWords oracleBase oracleWords stack stackWords)
    (hmemFit : ∀ k < stackWords, Fits W (x.mem (stack + k)))
    (hx : invariant (x.comap (entryOracleBank r)))
    (hstream : let stream := entryStream (pathEntryPlan construction η ν u) 0
      let words := 8 * stream.length
      x.regs streamEnd = pc + words ∧ Fits W (pc + words) ∧
        DisjointWords stack stackWords pc words ∧ DisjointWords oracleBase oracleWords pc words ∧
        EntryStreamAt x pc stream) :
    let top := jStar + (j - jStar)
    let branch := (j - jStar) + loweringCount jStar (j - jStar)
    let calls := (2 * top) ^ (top ^ 2 / 2)
    ∃ y, ExecWithin W (entryInterpreterCode oracle slots) x y
        ((branch + 1) * calls * entryInstructionCost top + calls * cost + 6) ∧
      y.regs result = stageWord jStar ((pathEntryPlan construction η ν u).eval values) ∧
      invariant (y.comap (entryOracleBank r)) ∧ EntryFrame stack stackWords oracleBase oracleWords x y := by
  let plan := pathEntryPlan construction η ν u
  let stream := entryStream plan 0
  let branch := (j - jStar) + loweringCount jStar (j - jStar)
  let top := jStar + (j - jStar)
  let calls := (2 * top) ^ (top ^ 2 / 2)
  have hDepth : entryPlanDepth plan ≤ branch := by
    simpa only [plan, pathEntryPlan, branch, Nat.zero_add] using
      (entry_terminal_plan_depth_le (B := 0) (j - jStar) (construction.label η).val ν
        EntryPlan.query (fun _ => Nat.zero_le _) u)
  have hCalls : plan.calls ≤ calls :=
    calls_terminalPlan_query_le (j - jStar) (construction.label η).val ν u
  have hQuery : plan.queriesAtMost (2 * top ^ 2) :=
    queriesAtMost_terminalPlan_query hjStar (j - jStar) (construction.label η).val ν u hu
  have hValid := entry_stream_valid plan 0 (stackWords := stackWords) (by dsimp only [branch] at hDepth; omega) hQuery
  obtain ⟨hEnd, hPcFit, hSepStack, hSepOracle, hSource⟩ := hstream
  obtain ⟨y, hy, hyVal, hyInv, hyFrame⟩ := entry_interpreter_exec h stream hValid hW (by omega) hpc hEnd
    hStack hPcFit hStackFit hsep hSepStack hSepOracle hmemFit hSource hx
  rw [entry_stream_queries plan] at hy
  rw [entry_stream_eval plan] at hyVal
  have hLen : stream.length ≤ (branch + 1) * calls :=
    (entry_stream_length_le plan 0).trans (Nat.mul_le_mul (by omega) hCalls)
  exact ⟨y, hy.mono (Nat.add_le_add_right (Nat.add_le_add
      (Nat.mul_le_mul_right _ hLen) (Nat.mul_le_mul_right _ hCalls)) _), hyVal, hyInv, hyFrame⟩

end EntryInterpreterMachine

namespace EntryGeneratorRegs

abbrev bottom : Fin 50 := 0
abbrev top : Fin 50 := 1
abbrev ordinal : Fin 50 := 2
abbrev inputMask : Fin 50 := 3
abbrev treeBase : Fin 50 := 4
abbrev modulusBase : Fin 50 := 5
abbrev levelBase : Fin 50 := 6
abbrev frameBase : Fin 50 := 7
abbrev streamBase : Fin 50 := 8
abbrev streamNext : Fin 50 := 9
abbrev levelEnd : Fin 50 := 10
abbrev frame : Fin 50 := 11
abbrev level : Fin 50 := 12
abbrev mask : Fin 50 := 13
abbrev dst : Fin 50 := 14
abbrev phase : Fin 50 := 15
abbrev pending : Fin 50 := 16
abbrev selected : Fin 50 := 17
abbrev tag : Fin 50 := 18
abbrev argA : Fin 50 := 19
abbrev argB : Fin 50 := 20
abbrev degree : Fin 50 := 21
abbrev modulus : Fin 50 := 22
abbrev point : Fin 50 := 23
abbrev addr : Fin 50 := 24
abbrev tmp : Fin 50 := 25
abbrev argC : Fin 50 := 26
abbrev one : Fin 50 := 27
abbrev zero : Fin 50 := 28
abbrev two : Fin 50 := 29
abbrev four : Fin 50 := 30
abbrev five : Fin 50 := 31
abbrev six : Fin 50 := 32
abbrev seven : Fin 50 := 33
abbrev eight : Fin 50 := 34
abbrev running : Fin 50 := 35
abbrev stage : Fin 50 := 36
abbrev node : Fin 50 := 37
abbrev counter : Fin 50 := 38
abbrev side : Fin 50 := 39
abbrev remainder : Fin 50 := 40
abbrev width : Fin 50 := 41
abbrev aux : Fin 50 := 42

end EntryGeneratorRegs

open EntryGeneratorRegs

private def entryGeneratorRotateBank : Fin 7 → Fin 50 := ![43, 44, 45, 46, 47, 48, 49]

private def readEntryLevel : Code Basis.standard 50 :=
  ram[
    addr ← level; tag ← *addr; addr ← addr + one; argA ← *addr;
    addr ← addr + one; argB ← *addr; addr ← addr + one; degree ← *addr;
    addr ← addr + one; modulus ← *addr; addr ← addr + one; point ← *addr
  ]

private def writeEntryFrame : Code Basis.standard 50 :=
  ram[
    addr ← frame; *addr ← level; addr ← addr + one; *addr ← mask;
    addr ← addr + one; *addr ← dst; addr ← addr + one; *addr ← phase;
    addr ← addr + one; *addr ← pending; addr ← addr + one; *addr ← selected
  ]

private def readEntryFrame : Code Basis.standard 50 :=
  ram[
    addr ← frame; level ← *addr; addr ← addr + one; mask ← *addr;
    addr ← addr + one; dst ← *addr; addr ← addr + one; phase ← *addr;
    addr ← addr + one; pending ← *addr; addr ← addr + one; selected ← *addr
  ]

private def pushEntryFrame : Code Basis.standard 50 :=
  ram[
    frame ← frame + six; level ← level + six;
    phase ← zero; pending ← zero; selected ← zero; ⟪writeEntryFrame⟫
  ]

private def popEntryFrame : Code Basis.standard 50 :=
  ram[
    if frameBase < frame then [frame ← frame - six] else [running ← zero]
  ]

private def emitEntryRecord : Code Basis.standard 50 :=
  ram[
    *streamNext ← tag; streamNext ← streamNext + one;
    *streamNext ← dst; streamNext ← streamNext + one;
    *streamNext ← argA; streamNext ← streamNext + one;
    *streamNext ← argB; streamNext ← streamNext + one;
    *streamNext ← argC; streamNext ← streamNext + one;
    *streamNext ← degree; streamNext ← streamNext + one;
    *streamNext ← modulus; streamNext ← streamNext + one;
    *streamNext ← point; streamNext ← streamNext + one
  ]

private def emitEntryQuery : Code Basis.standard 50 :=
  ram[
    tag ← zero; argA ← mask; argB ← zero; argC ← zero;
    degree ← zero; modulus ← zero; point ← zero;
    ⟪emitEntryRecord⟫; ⟪popEntryFrame⟫
  ]

private def generateEntryChild : Code Basis.standard 50 :=
  let rot := entryGeneratorRotateBank
  let rotOut := rot 0
  let rotWidth := rot 1
  let rotMask := rot 2
  let rotShift := rot 3
  ram[
    if phase = zero then [
      phase ← one; ⟪writeEntryFrame⟫;
      rotWidth ← argA; rotMask ← mask; rotShift ← argB; ⟪rotateMaskCode.rename rot⟫;
      mask ← rotOut; ⟪pushEntryFrame⟫
    ] else [
      tag ← one; argA ← dst; argB ← degree + four; argC ← zero;
      ⟪emitEntryRecord⟫; ⟪popEntryFrame⟫
    ]
  ]

private def entryBitSearchStep : Code Basis.standard 50 :=
  ram[
    width ← width / two; argC ← aux >>> width;
    if zero < argC then [aux ← argC; tmp ← tmp + width] else [aux ← aux]
  ]

private def entryHighestBit : Code Basis.standard 50 :=
  ram[
    width ← top + one; width ← one <<< width; aux ← pending; tmp ← zero;
    while one < width do [⟪entryBitSearchStep⟫];
    argC ← one <<< tmp
  ]

private def generateEntryTerm : Code Basis.standard 50 :=
  ram[
    ⟪entryHighestBit⟫;
    selected ← argB &&& argC; selected ← selected / argC;
    pending ← pending ^^^ argC; phase ← #3; ⟪writeEntryFrame⟫;
    mask ← mask ||| argC; dst ← dst + two; ⟪pushEntryFrame⟫
  ]

private def emitEntryAndResumeLower : Code Basis.standard 50 :=
  ram[⟪emitEntryRecord⟫; phase ← two; ⟪writeEntryFrame⟫]

private def generateEntryLower : Code Basis.standard 50 :=
  ram[
    if phase = zero then [
      pending ← argA; phase ← one; ⟪writeEntryFrame⟫;
      dst ← dst + one; ⟪pushEntryFrame⟫
    ] else [
      if phase = one then [
        tag ← #3; argA ← zero; argB ← zero; argC ← zero;
        degree ← zero; modulus ← zero; point ← zero;
        ⟪emitEntryAndResumeLower⟫
      ] else [
        if phase = two then [
          if zero < pending then [⟪generateEntryTerm⟫] else [⟪popEntryFrame⟫]
        ] else [
          tag ← two; argA ← dst + two; argB ← selected; argC ← dst + one;
          ⟪emitEntryAndResumeLower⟫
        ]
      ]
    ]
  ]

private def skipEntryLevel : Code Basis.standard 50 :=
  ram[level ← level + six; ⟪writeEntryFrame⟫]

private def generateEntryStep : Code Basis.standard 50 :=
  ram[
    ⟪readEntryFrame⟫;
    if level < levelEnd then [
      ⟪readEntryLevel⟫;
      if tag = zero then [⟪skipEntryLevel⟫] else [
        if tag = one then [⟪generateEntryChild⟫] else [⟪generateEntryLower⟫]
      ]
    ] else [⟪emitEntryQuery⟫]
  ]

private def initializeEntryGenerator : Code Basis.standard 50 :=
  ram[
    streamNext ← streamBase; frame ← frameBase; level ← levelBase;
    mask ← inputMask; dst ← zero; phase ← zero; pending ← zero; selected ← zero;
    ⟪writeEntryFrame⟫; running ← one
  ]

/-- Emit an entry stream from the prepared descriptor block in registers 6 and 10.
Registers 3, 7, and 8 contain the input mask, frame base, and stream base. The logical
highest stage is in register 1 and the constants in registers 27–33 are initialized. -/
def entryGeneratorFromLevelsCode : Code Basis.standard 50 :=
  .seq initializeEntryGenerator (.loop (.lt zero running) generateEntryStep)

/-- Emit the postfix entry stream for a terminal and input position mask. Registers 0–8
hold the bottom and top stages, terminal ordinal, position mask, preorder workspace base,
stage modulus table base, descriptor workspace base, frame stack base, and stream base.
Register 9 returns the end address of the stream. The three output workspaces are separate. -/
def entryGeneratorCode : Code Basis.standard 50 :=
  ram[
    zero ← #0; one ← #1; two ← #2; four ← #4; five ← #5; six ← #6;
    seven ← #7; ⟪entryLevelsCode⟫; ⟪entryGeneratorFromLevelsCode⟫
  ]

private theorem entry_bit_search_step_exec {W exponent limit original : ℕ} {x : Data 50}
    (htwo : x.regs two = 2) (hzero : x.regs zero = 0)
    (hw : x.regs width = 2 ^ (exponent + 1)) (hoff : x.regs tmp + x.regs width ≤ limit)
    (haux : x.regs aux = original >>> x.regs tmp) (hpos : 0 < x.regs aux)
    (hbound : x.regs aux < 2 ^ x.regs width) (hlimit : Fits W limit) (horiginal : Fits W original) :
    ∃ y, ExecWithin W entryBitSearchStep x y 6 ∧
      y.regs width = 2 ^ exponent ∧ y.regs tmp + y.regs width ≤ limit ∧
      y.regs aux = original >>> y.regs tmp ∧ 0 < y.regs aux ∧ y.regs aux < 2 ^ y.regs width ∧
      y.regs two = 2 ∧ y.regs zero = 0 ∧ y.regs one = x.regs one ∧ y.mem = x.mem := by
  let half := 2 ^ exponent
  let high := x.regs aux >>> half
  have hw' : x.regs width = half + half := by rw [hw, pow_succ]; omega
  have hhalf : x.regs width / 2 = half := by omega
  have hhalfFit : Fits W half := hlimit.of_le (by omega)
  have hauxFit : Fits W (x.regs aux) := horiginal.of_le (haux.symm ▸ Nat.shiftRight_le _ _)
  have hhighFit : Fits W high := hauxFit.of_le (Nat.shiftRight_le _ _)
  have htotalFit : Fits W (x.regs tmp + half) := hlimit.of_le (by omega)
  have hpow : 2 ^ x.regs width = 2 ^ half * 2 ^ half := by rw [hw', pow_add]
  have hhighLt : high < 2 ^ half := by
    change x.regs aux >>> half < 2 ^ half
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    rwa [← hpow]
  have hcombined : high = original >>> (x.regs tmp + half) := by
    change x.regs aux >>> half = _
    rw [haux, Nat.shiftRight_add]
  have hshift : x.regs aux >>> half = high := rfl
  unfold entryBitSearchStep
  by_cases htop : 0 < high
  · wram_exec [htwo, hzero, hhalf, hhalfFit, hshift, hhighFit, htop, htotalFit]
    wram_simp [htwo, hzero, hhalf, hshift, htop, hhighLt, hcombined]
    omega
  · have hzeroHigh : high = 0 := Nat.eq_zero_of_not_pos htop
    have hlowLt : x.regs aux < 2 ^ half := by
      change x.regs aux >>> half = 0 at hzeroHigh
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at hzeroHigh
      exact hzeroHigh
    wram_exec [htwo, hzero, hhalf, hhalfFit, hshift, hhighFit, hzeroHigh]
    wram_simp [htwo, hzero, hhalf, hshift, hzeroHigh, haux, hpos, hlowLt]
    omega

private theorem entry_highest_bit_exec {W J p : ℕ} {x : Data 50}
    (hTop : x.regs top = J) (hPending : x.regs pending = p)
    (hOne : x.regs one = 1) (hTwo : x.regs two = 2) (hZero : x.regs zero = 0)
    (hW : J + 1 < W) (hPositive : 0 < p) (hpFit : Fits W p)
    (hpBound : p < 2 ^ (2 ^ (J + 1))) :
    ∃ y, ExecWithin W entryHighestBit x y (8 * (J + 1) + 7) ∧
      y.regs argC = 1 <<< p.log2 ∧ y.mem = x.mem := by
  let limit := 2 ^ (J + 1)
  let I (a : Data 50) :=
    a.regs width = 2 ^ (a.regs width).log2 ∧
    a.regs tmp + a.regs width ≤ limit ∧
    a.regs aux = p >>> a.regs tmp ∧ 0 < a.regs aux ∧ a.regs aux < 2 ^ a.regs width ∧
    a.regs two = 2 ∧ a.regs zero = 0 ∧ a.regs one = 1 ∧ a.mem = x.mem
  have hLimitFit : Fits W limit := Nat.pow_lt_pow_right (by decide) hW
  have hTmpFit : Fits W (J + 1) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hW.le)
  have hShift : 1 <<< (J + 1) = limit := by simp [Nat.shiftLeft_eq, limit]
  unfold entryHighestBit
  wram_exec [hTop, hPending, hOne, hTwo, hZero, hTmpFit, hShift, hLimitFit]
  apply WP.name
  intro setup hsetup
  have hsWidth : setup.regs width = limit := by rw [hsetup]; rfl
  have hsAux : setup.regs aux = p := by rw [hsetup]; rfl
  have hsTmp : setup.regs tmp = 0 := by rw [hsetup]; rfl
  have hsLog : (setup.regs width).log2 = J + 1 := by rw [hsWidth, show limit = 2 ^ (J + 1) from rfl, Nat.log2_two_pow]
  have hInit : I setup := by
    refine ⟨?_, ?_, ?_, hsAux.symm ▸ hPositive, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsLog, hsWidth]
    · rw [hsTmp, hsWidth, Nat.zero_add]
    · rw [hsAux, hsTmp, Nat.shiftRight_zero]
    · rwa [hsAux, hsWidth]
    · rw [hsetup]; exact hTwo
    · rw [hsetup]; exact hZero
    · rw [hsetup]; exact hOne
    · rw [hsetup]; rfl
  have hbody (a : Data 50) (ha : I a) (hguard : (Cond.lt one width).Holds a) :
      ∃ b, ExecWithin W entryBitSearchStep a b 6 ∧ I b ∧ (b.regs width).log2 < (a.regs width).log2 := by
    obtain ⟨hw, hlim, haux, hpos, hbound, htwo, hzero, hone, hmem⟩ := ha
    have hguard' : 1 < a.regs width := hone ▸ hguard
    have he : 0 < (a.regs width).log2 := by
      by_contra! h
      rw [show (a.regs width).log2 = 0 by omega, pow_zero] at hw
      omega
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hw' : a.regs width = 2 ^ (i + 1) := hw.trans (congrArg (fun e : ℕ => 2 ^ e) hi)
    obtain ⟨b, hb, hwB, hlB, hauxB, hpB, hboundB, hzB, hz0B, honeB, hmB⟩ :=
      entry_bit_search_step_exec htwo hzero hw' hlim haux hpos hbound hLimitFit hpFit
    have hiB : (b.regs width).log2 = i := by rw [hwB, Nat.log2_two_pow]
    refine ⟨b, hb, ⟨?_, hlB, hauxB, hpB, hboundB, hzB, hz0B, honeB.trans hone, hmB.trans hmem⟩, ?_⟩
    · rw [hiB]
      exact hwB
    · rw [hiB, hi]
      exact Nat.lt_succ_self _
  obtain ⟨z, hz, hzI, hzStop⟩ := ExecWithin.loop_invariant (cond := .lt one width) I
    (fun a => (a.regs width).log2) hbody hInit
  rw [hsLog] at hz
  apply WP.of_execWithin hz
  obtain ⟨hw, _, haux, hpos, hbound, _, _, hone, hmem⟩ := hzI
  have hstop : z.regs width ≤ 1 := by
    rwa [Cond.holds_lt, hone, not_lt] at hzStop
  have hwOne : z.regs width = 1 := by
    have hh : 0 < z.regs width := hw.symm ▸ Nat.two_pow_pos _
    omega
  have hauxOne : z.regs aux = 1 := by rw [hwOne] at hbound; omega
  have hdiv : p / 2 ^ z.regs tmp = 1 := by rw [← Nat.shiftRight_eq_div_pow, ← haux, hauxOne]
  have hLo : 2 ^ z.regs tmp ≤ p := by
    have ht : 1 ≤ p / 2 ^ z.regs tmp := by rw [hdiv]
    simpa only [one_mul] using (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp ht
  have hHi : p < 2 ^ (z.regs tmp + 1) := by
    rw [pow_succ, Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hdiv]
    decide
  have hzIndex : z.regs tmp = p.log2 := ((Nat.log2_eq_iff hPositive.ne').2 ⟨hLo, hHi⟩).symm
  have hbitFit : Fits W (1 <<< p.log2) := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact hpFit.of_le (Nat.log2_self_le hPositive.ne')
  wram_exec [hone, hzIndex, hbitFit]
  wram_simp [hone, hzIndex, hmem]

open DesignPIR.Lib.Tables in
private theorem emit_entry_record_exec {W : ℕ} {x : Data 50}
    (hone : x.regs one = 1) (hfit : Fits W (x.regs streamNext + 8)) :
    ∃ y, ExecWithin W emitEntryRecord x y 16 ∧
      y.regs streamNext = x.regs streamNext + 8 ∧
      (∀ i : Fin 8, y.mem (x.regs streamNext + i.val) =
        (![x.regs tag, x.regs dst, x.regs argA, x.regs argB, x.regs argC, x.regs degree,
          x.regs modulus, x.regs point] : Fin 8 → ℕ) i) ∧
      FrameWords x y (x.regs streamNext) 8 ∧
      (∀ i : Fin 50, i ≠ streamNext → y.regs i = x.regs i) := by
  have hf (i : ℕ) (hi : i ≤ 8) : Fits W (x.regs streamNext + i) := hfit.of_le (by omega)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  have h5 := hf 5 (by decide)
  have h6 := hf 6 (by decide)
  have h7 := hf 7 (by decide)
  unfold emitEntryRecord
  wram_exec [hone, h1, h2, h3, h4, h5, h6, h7, hfit, Nat.add_assoc]
  wram_simp [hone, Nat.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Data.write_mem, Function.update, Nat.add_left_cancel_iff]
  · intro p hp
    have hne (i : ℕ) (hi : i < 8) : p ≠ x.regs streamNext + i := by
      unfold OutsideWords at hp
      omega
    simp only [Data.set_mem, Data.write_mem_of_ne (hne 7 (by decide)), Data.write_mem_of_ne (hne 6 (by decide)),
      Data.write_mem_of_ne (hne 5 (by decide)), Data.write_mem_of_ne (hne 4 (by decide)),
      Data.write_mem_of_ne (hne 3 (by decide)), Data.write_mem_of_ne (hne 2 (by decide)),
      Data.write_mem_of_ne (hne 1 (by decide)), Data.write_mem_of_ne (show p ≠ x.regs streamNext from hne 0 (by decide))]
  · intro i hi
    simp only [Data.set_regs_of_ne hi, Data.write_regs]

/-- One pending computation in the stream generator's frame stack. The level is a word
address; destinations are offsets in the evaluator's separate result stack. -/
structure EntryGeneratorFrame where
  level : ℕ
  mask : ℕ
  destination : ℕ
  phase : ℕ
  pending : ℕ
  selected : ℕ

/-- The traversal frame uses six consecutive words. -/
def EntryGeneratorFrame.words (f : EntryGeneratorFrame) : Fin 6 → ℕ :=
  ![f.level, f.mask, f.destination, f.phase, f.pending, f.selected]

private def entryFrameRegs (x : Data 50) : EntryGeneratorFrame :=
  ⟨x.regs level, x.regs mask, x.regs dst, x.regs phase, x.regs pending, x.regs selected⟩

open DesignPIR.Lib.Tables in
private theorem write_entry_frame_exec {W : ℕ} {x : Data 50}
    (hone : x.regs one = 1) (hfit : Fits W (x.regs frame + 5)) :
    ∃ y, ExecWithin W writeEntryFrame x y 12 ∧
      (∀ i : Fin 6, y.mem (x.regs frame + i.val) = (entryFrameRegs x).words i) ∧
      FrameWords x y (x.regs frame) 6 ∧ (∀ i : Fin 50, i ≠ addr → y.regs i = x.regs i) := by
  have hf (i : ℕ) (hi : i ≤ 5) : Fits W (x.regs frame + i) := hfit.of_le (by omega)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  unfold writeEntryFrame
  wram_exec [hone, h1, h2, h3, h4, hfit, Nat.add_assoc]
  wram_simp [hone, Nat.add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [entryFrameRegs, EntryGeneratorFrame.words, Data.write_mem, Function.update, Nat.add_left_cancel_iff]
  · intro p hp
    have hne (i : ℕ) (hi : i < 6) : p ≠ x.regs frame + i := by
      unfold OutsideWords at hp
      omega
    simp only [Data.set_mem, Data.write_mem_of_ne (hne 5 (by decide)), Data.write_mem_of_ne (hne 4 (by decide)),
      Data.write_mem_of_ne (hne 3 (by decide)), Data.write_mem_of_ne (hne 2 (by decide)),
      Data.write_mem_of_ne (hne 1 (by decide)), Data.write_mem_of_ne (show p ≠ x.regs frame from hne 0 (by decide))]
  · intro i hi
    simp only [Data.set_regs_of_ne hi, Data.write_regs]

private theorem read_entry_frame_exec {W : ℕ} {x : Data 50} (f : EntryGeneratorFrame)
    (hone : x.regs one = 1) (hfit : Fits W (x.regs frame + 5))
    (hdata : ∀ i : Fin 6, x.mem (x.regs frame + i.val) = f.words i) :
    ∃ y, ExecWithin W readEntryFrame x y 12 ∧ entryFrameRegs y = f ∧ y.mem = x.mem ∧
      (∀ i : Fin 50, i ≠ addr → i ≠ level → i ≠ mask → i ≠ dst → i ≠ phase → i ≠ pending →
        i ≠ selected → y.regs i = x.regs i) := by
  have hf (i : ℕ) (hi : i ≤ 5) : Fits W (x.regs frame + i) := hfit.of_le (by omega)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  have m0 : x.mem (x.regs frame) = f.level := hdata 0
  have m1 : x.mem (x.regs frame + 1) = f.mask := hdata 1
  have m2 : x.mem (x.regs frame + 2) = f.destination := hdata 2
  have m3 : x.mem (x.regs frame + 3) = f.phase := hdata 3
  have m4 : x.mem (x.regs frame + 4) = f.pending := hdata 4
  have m5 : x.mem (x.regs frame + 5) = f.selected := hdata 5
  unfold readEntryFrame
  wram_exec [hone, h1, h2, h3, h4, hfit, Nat.add_assoc]
  wram_simp [hone, m0, m1, m2, m3, m4, m5, Nat.add_assoc]
  refine ⟨?_, ?_⟩
  · cases f
    rfl
  · intro i h0 h1 h2 h3 h4 h5 h6
    simp only [Data.set_regs_of_ne h0, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
      Data.set_regs_of_ne h3, Data.set_regs_of_ne h4, Data.set_regs_of_ne h5, Data.set_regs_of_ne h6]

/-- The decoder and the entry oracle use the same position-mask encoding. -/
theorem entry_mask_eq_finset_position_mask {top : ℕ} (positions : Finset (Fin (lagrangeWidth top))) :
    entryMask positions = finsetPositionMask positions := by
  simp only [entryMask, finsetPositionMask, positionMask, List.foldl_map]

private theorem finset_position_mask_test_bit {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    (finsetPositionMask s).testBit i.val = decide (i ∈ s) := by
  rw [finsetPositionMask, positionMask_testBit]
  simp only [decide_eq_decide, List.mem_map, Finset.mem_sort]
  exact ⟨fun ⟨k, hk, he⟩ => Fin.ext he ▸ hk, fun hi => ⟨i, hi, rfl⟩⟩

private theorem finset_position_mask_lt {n : ℕ} (s : Finset (Fin n)) : finsetPositionMask s < 2 ^ n := by
  apply positionMask_lt
  intro i hi
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
  exact a.isLt

private theorem finset_position_mask_insert {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    finsetPositionMask (insert i s) = finsetPositionMask s ||| (1 <<< i.val) := by
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < n
  · let k : Fin n := ⟨p, hp⟩
    change (finsetPositionMask (insert i s)).testBit k.val = _
    rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      finset_position_mask_test_bit, show p = k.val from rfl, finset_position_mask_test_bit]
    simp [Fin.ext_iff, Bool.or_comm, eq_comm]
  · have he := Nat.pow_le_pow_right two_pos (Nat.le_of_not_gt hp)
    have hi : i.val ≠ p := by have := i.isLt; omega
    rw [Nat.testBit_lt_two_pow ((finset_position_mask_lt (insert i s)).trans_le he), Nat.testBit_or,
      Nat.testBit_lt_two_pow ((finset_position_mask_lt s).trans_le he), Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow_of_ne hi]
    rfl

private theorem finset_position_mask_child {j : ℕ} (pivot : Fin (lagrangeWidth (j + 1)))
    (right : Bool) (set : Finset (Fin (lagrangeWidth j))) :
    finsetPositionMask (set.image (lagrangeChildMap j pivot right)) =
      rotateMask (lagrangeWidth (j + 1)) (finsetPositionMask set)
        ((pivot.val + 1 + right.toNat * lagrangeWidth j) % lagrangeWidth (j + 1)) := by
  let ps := (set.sort (· ≤ ·)).map Fin.val
  let w := lagrangeWidth (j + 1)
  let shift := (pivot.val + 1 + right.toNat * lagrangeWidth j) % w
  have hWidth : w = 2 * lagrangeWidth j + 1 := by
    change lagrangeWidth (j + 1) = _
    unfold lagrangeWidth
    rw [pow_succ]
    have := Nat.two_pow_pos (j + 1)
    omega
  have hw : 0 < w := by omega
  have hp (p : ℕ) (h : p ∈ ps) : p < w := by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    exact r.isLt.trans_le (by omega)
  change finsetPositionMask (set.image (lagrangeChildMap j pivot right)) = rotateMask w (positionMask ps) shift
  rw [rotateMask_positionMask ps (Nat.mod_lt _ hw) hp]
  apply Nat.eq_of_testBit_eq
  intro p
  rw [finsetPositionMask, positionMask_testBit, positionMask_testBit, decide_eq_decide]
  have hmap (r : Fin (lagrangeWidth j)) :
      (lagrangeChildMap j pivot right r).val = (r.val + shift) % w := by
    rw [lagrangeChildMap_val]
    simp only [cyclePosition, shift, hWidth, Nat.add_mod_mod]
    congr 1
    omega
  simp only [ps, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, ⟨r, hr, rfl⟩, hval⟩
    exact ⟨r.val, ⟨r, hr, rfl⟩, (hmap r).symm.trans hval⟩
  · rintro ⟨k, ⟨r, hr, rfl⟩, hval⟩
    exact ⟨lagrangeChildMap j pivot right r, ⟨r, hr, rfl⟩, (hmap r).trans hval⟩

private theorem xor_highest_eq_mod (mask : ℕ) (hmask : mask ≠ 0) :
    mask ^^^ 2 ^ mask.log2 = mask % 2 ^ mask.log2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_mod_two_pow]
  rcases lt_trichotomy i mask.log2 with h | rfl | h
  · simp [h, h.ne']
  · simp [Nat.testBit_log2 hmask]
  · have hbit := Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le
      (Nat.pow_le_pow_right two_pos (show mask.log2 + 1 ≤ i by omega)) : mask < 2 ^ i)
    simp [hbit, h.ne, (Nat.not_lt_of_ge h.le)]

/-- Positions in a nonzero lowering mask, listed in the order used by Horner evaluation. -/
def descendingEntryBits (mask : ℕ) : List ℕ :=
  if h : mask = 0 then [] else mask.log2 :: descendingEntryBits (mask % 2 ^ mask.log2)
termination_by mask
decreasing_by exact (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.log2_self_le h)

private theorem descending_entry_bits_spec (mask : ℕ) :
    (descendingEntryBits mask).Pairwise (· > ·) ∧
      ∀ i, i ∈ descendingEntryBits mask ↔ mask.testBit i = true := by
  induction mask using Nat.strong_induction_on with
  | _ mask ih =>
    by_cases hz : mask = 0
    · subst mask
      rw [descendingEntryBits, dite_eq_left rfl]
      simp
    · rw [descendingEntryBits, dite_eq_right hz]
      have hm : mask % 2 ^ mask.log2 < mask := (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.log2_self_le hz)
      obtain ⟨hsort, hmem⟩ := ih _ hm
      refine ⟨List.Pairwise.cons (fun i hi => ?_) hsort, ?_⟩
      · have hh := (hmem i).mp hi
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hh
        exact of_decide_eq_true hh.1
      · intro i
        rw [List.mem_cons, hmem, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
        rcases lt_trichotomy i mask.log2 with hi | rfl | hi
        · simp [hi, hi.ne]
        · simp [Nat.testBit_log2 hz]
        · have hbit := Nat.testBit_lt_two_pow (Nat.lt_log2_self.trans_le
            (Nat.pow_le_pow_right two_pos (show mask.log2 + 1 ≤ i by omega)) : mask < 2 ^ i)
          simp [hbit, hi.ne', Nat.not_lt_of_ge hi.le]

private theorem descending_entry_bits_position_mask {n : ℕ} (s : Finset (Fin n)) :
    descendingEntryBits (finsetPositionMask s) = ((s.sort (· ≤ ·)).map Fin.val).reverse := by
  have h := descending_entry_bits_spec (finsetPositionMask s)
  refine h.1.eq_of_mem_iff ?_ ?_
  · rw [List.pairwise_reverse]
    exact (List.sortedLT_iff_pairwise.mp s.sortedLT_sort).map _ (fun _ _ hlt => hlt)
  · intro i
    rw [h.2, List.mem_reverse, finsetPositionMask, positionMask_testBit, decide_eq_true_eq]

private theorem descending_entry_bits_order_iso {n : ℕ} (s : Finset (Fin n)) :
    descendingEntryBits (finsetPositionMask s) =
      (List.finRange s.card).reverse.map (fun i => (s.orderIsoOfFin rfl i).val.val) := by
  rw [descending_entry_bits_position_mask, List.map_reverse]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hl hr
    simp only [List.getElem_map, List.getElem_finRange]
    rfl

/-- The postfix words emitted from numeric branch descriptors. Each descriptor has six
fields in the order tag, two arguments, degree, modulus, and interpolation point. -/
def entryWordsFromLevels : List (Fin 6 → ℕ) → ℕ → ℕ → List (Fin 8 → ℕ)
  | [], mask, dst => [![0, dst, mask, 0, 0, 0, 0, 0]]
  | row :: tail, mask, dst =>
    if row 0 = 0 then entryWordsFromLevels tail mask dst
    else if row 0 = 1 then
      entryWordsFromLevels tail (rotateMask (row 1) mask (row 2)) dst ++
        [![1, dst, dst, row 3 + 4, 0, row 3, row 4, row 5]]
    else
      entryWordsFromLevels tail mask (dst + 1) ++ [![3, dst, 0, 0, 0, 0, 0, 0]] ++
        ((descendingEntryBits (row 1)).flatMap fun i =>
          entryWordsFromLevels tail (mask ||| (1 <<< i)) (dst + 2) ++
            [![2, dst, dst + 2, (row 2).testBit i |>.toNat, dst + 1, row 3, row 4, row 5]])

private def entryLevelCalls : List (Fin 6 → ℕ) → ℕ
  | [] => 1
  | row :: rest =>
    if row 0 ≤ 1 then entryLevelCalls rest
    else ((descendingEntryBits (row 1)).length + 1) * entryLevelCalls rest

/-- Number of traversal iterations for the numeric descriptor list. -/
def entryLevelIterations : List (Fin 6 → ℕ) → ℕ
  | [] => 1
  | row :: rest =>
    if row 0 = 0 then entryLevelIterations rest + 1
    else if row 0 = 1 then entryLevelIterations rest + 2
    else
      let len := (descendingEntryBits (row 1)).length
      (len + 1) * entryLevelIterations rest + 2 * len + 3

private theorem entry_level_calls_pos (levels : List (Fin 6 → ℕ)) : 0 < entryLevelCalls levels := by
  induction levels with
  | nil => decide
  | cons row rest ih =>
    rw [entryLevelCalls]
    split
    · exact ih
    · positivity

private theorem entry_level_iterations_le (levels : List (Fin 6 → ℕ)) :
    entryLevelIterations levels ≤ (3 * levels.length + 1) * entryLevelCalls levels := by
  induction levels with
  | nil => decide
  | cons row rest ih =>
    have hpos := entry_level_calls_pos rest
    rw [entryLevelIterations, entryLevelCalls, List.length_cons]
    by_cases h0 : row 0 = 0
    · rw [ite_eq_left h0, ite_eq_left (by omega : row 0 ≤ 1)]
      rw [show 3 * (rest.length + 1) + 1 = 3 * rest.length + 1 + 3 by omega,
        Nat.add_mul]
      omega
    · rw [ite_eq_right h0]
      by_cases h1 : row 0 = 1
      · rw [ite_eq_left h1, ite_eq_left (by omega : row 0 ≤ 1)]
        rw [show 3 * (rest.length + 1) + 1 = 3 * rest.length + 1 + 3 by omega,
          Nat.add_mul]
        omega
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬row 0 ≤ 1)]
        let m := (descendingEntryBits (row 1)).length
        change (m + 1) * entryLevelIterations rest + 2 * m + 3 ≤
          (3 * (rest.length + 1) + 1) * ((m + 1) * entryLevelCalls rest)
        have hlen : 2 * m + 3 ≤ 3 * ((m + 1) * entryLevelCalls rest) := by
          have hprod := Nat.le_mul_of_pos_right (m + 1) hpos
          omega
        calc
          _ ≤ (m + 1) * ((3 * rest.length + 1) * entryLevelCalls rest) +
              3 * ((m + 1) * entryLevelCalls rest) := by
            simpa only [Nat.add_assoc] using (Nat.add_le_add (Nat.mul_le_mul_left _ ih) hlen)
          _ = _ := by ring


private noncomputable def traceLoweringDescriptor {j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j) : Fin 6 → ℕ :=
  (entryLoweringLevel j (decodedLoweringOfTrace trace k)).record

private noncomputable def traceChildDescriptor {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) (right : Bool) : Fin 6 → ℕ :=
  (entryChildLevel j (decodedNodeOfTrace stage ρ) right).record

private theorem entry_words_applyLowering {top j : ℕ}
    {lowerings : Fin j → LoweringInterpolationData (j + 1)}
    (trace : StageLoweringTrace j lowerings) (k : Fin j)
    (tail : List (Fin 6 → ℕ))
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hp : ∀ v dst, entryWordsFromLevels tail (finsetPositionMask v) dst = (entryStream (prior v) dst).map EntryInstruction.words)
    (u : Finset (Fin (lagrangeWidth (j + 1)))) (dst : ℕ) :
    entryWordsFromLevels (traceLoweringDescriptor trace k :: tail) (finsetPositionMask u) dst =
      (entryStream (applyLowering trace k prior u) dst).map EntryInstruction.words := by
  cases hs : trace.choice k with
  | none =>
    have hdesc : traceLoweringDescriptor trace k =
        ![0, 0, 0, stageFieldDegree (j + 1), stageModulus (j + 1), 0] := by
      simp only [traceLoweringDescriptor, decodedLoweringOfTrace, hs, entryLoweringLevel,
        ite_true, EntryLevel.record]
    rw [hdesc, applyLowering, hs]
    exact hp u dst
  | some pair =>
    obtain ⟨s, x⟩ := pair
    let a := trace.current k.castSucc
    let p (i : Fin a.card) : Fin (lagrangeWidth (j + 1)) := a.orderIsoOfFin rfl i
    have hdesc : traceLoweringDescriptor trace k =
        ![2, finsetPositionMask a, finsetPositionMask s, stageFieldDegree (j + 1),
          stageModulus (j + 1), stageWord (j + 1) x.val] := by
      simp only [traceLoweringDescriptor, decodedLoweringOfTrace, hs, a, entryLoweringLevel,
        Bool.false_eq_true, ite_false, EntryLevel.record]
    rw [hdesc, applyLowering, hs]
    change (entryWordsFromLevels tail (finsetPositionMask u) (dst + 1) ++
      [![3, dst, 0, 0, 0, 0, 0, 0]] ++
      ((descendingEntryBits (finsetPositionMask a)).flatMap fun i =>
        entryWordsFromLevels tail (finsetPositionMask u ||| (1 <<< i)) (dst + 2) ++
          [![2, dst, dst + 2, (finsetPositionMask s).testBit i |>.toNat, dst + 1,
            stageFieldDegree (j + 1), stageModulus (j + 1), stageWord (j + 1) x.val]])) =
      ((entryStream (prior u) (dst + 1) ++ [EntryInstruction.clear dst] ++
        ((List.finRange a.card).reverse.flatMap fun i =>
          entryStream (prior (insert (p i) u)) (dst + 2) ++
            [EntryInstruction.horner dst (j + 1) (stageWord (j + 1) x.val) (decide (p i ∈ s))])).map
        EntryInstruction.words)
    rw [descending_entry_bits_order_iso, List.flatMap_map, hp, List.map_append, List.map_append,
      List.map_flatMap]
    congr 1
    apply congrArg (fun f => (List.finRange a.card).reverse.flatMap f)
    funext i
    rw [← finset_position_mask_insert, hp, List.map_append, finset_position_mask_test_bit]
    rfl

private theorem entry_words_stagePlan {top j : ℕ} (stage : TruncationStage j)
    (β : Fin stage.expansion.count) (tail : List (Fin 6 → ℕ))
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hp : ∀ v dst, entryWordsFromLevels tail (finsetPositionMask v) dst = (entryStream (prior v) dst).map EntryInstruction.words)
    (u : Finset (Fin (lagrangeWidth (j + 1)))) (dst : ℕ) :
    let trace := (stage.expansionTrace.label β).val
    entryWordsFromLevels ((List.finRange j).map (traceLoweringDescriptor trace) ++ tail) (finsetPositionMask u) dst =
      (entryStream (stagePlan stage β prior u) dst).map EntryInstruction.words := by
  let trace := (stage.expansionTrace.label β).val
  have h (rows : List (Fin j)) (v : Finset (Fin (lagrangeWidth (j + 1)))) (d : ℕ) :
      entryWordsFromLevels (rows.map (traceLoweringDescriptor trace) ++ tail) (finsetPositionMask v) d =
        (entryStream (rows.foldr (applyLowering trace) prior v) d).map EntryInstruction.words := by
    induction rows generalizing v d with
    | nil => exact hp v d
    | cons k rest ih => exact entry_words_applyLowering trace k _ _ ih v d
  exact h (List.finRange j) u dst

set_option maxHeartbeats 800000 in
private theorem entry_words_childPlan {top j : ℕ} (stage : TruncationStage j)
    (hExpansion : stage.expansionTrace.Valid) (hChild : stage.childTrace.Valid)
    (ρ : Fin stage.childLabels.count) (right : Bool) (tail : List (Fin 6 → ℕ))
    (prior : Finset (Fin (lagrangeWidth (j + 1))) → EntryPlan top (j + 1))
    (hp : ∀ v dst, entryWordsFromLevels tail (finsetPositionMask v) dst = (entryStream (prior v) dst).map EntryInstruction.words)
    (u : Finset (Fin (lagrangeWidth j))) (dst : ℕ) :
    let β := (stage.childTrace.label ρ).1
    let trace := (stage.expansionTrace.label β).val
    entryWordsFromLevels (traceChildDescriptor stage ρ right ::
      (List.finRange j).map (traceLoweringDescriptor trace) ++ tail) (finsetPositionMask u) dst =
      (entryStream (childPlan stage ρ right prior u) dst).map EntryInstruction.words := by
  have hparent := hChild.2 ρ
  rcases hchoose : stage.childTrace.label ρ with ⟨β, basis, left, rightPoint⟩
  rw [hchoose] at hparent
  have hpivot := (hExpansion.2 β).1
  have hd : traceChildDescriptor stage ρ right =
      ![1, lagrangeWidth (j + 1),
        ((stage.expansion.pivot β).val + 1 + right.toNat * lagrangeWidth j) % lagrangeWidth (j + 1),
        stageFieldDegree j, stageModulus j, stageWord j (if right then rightPoint.val else left.val)] := by
    have hwidth : lagrangeWidth (j + 1) = 2 * lagrangeWidth j + 1 := by
      unfold lagrangeWidth
      rw [pow_succ]
      have := Nat.two_pow_pos (j + 1)
      omega
    have hcycle : cyclePosition (lagrangeWidth j) (stage.expansion.pivot β).val right.toNat 0 =
        ((stage.expansion.pivot β).val + 1 + right.toNat * lagrangeWidth j) % lagrangeWidth (j + 1) := by
      unfold cyclePosition
      rw [Nat.add_zero, Nat.add_right_comm (stage.expansion.pivot β).val _ 1]
      exact congrArg (fun divisor => ((stage.expansion.pivot β).val + 1 +
        right.toNat * lagrangeWidth j) % divisor) hwidth.symm
    simp only [traceChildDescriptor, decodedNodeOfTrace, hchoose, entryChildLevel, EntryLevel.record,
      ← hpivot, hcycle]
    cases right <;> rfl
  simp only [hchoose, hd, childPlan, hparent]
  let stepMask := finsetPositionMask (u.image (lagrangeChildMap j (stage.expansion.pivot β) right))
  let step := stagePlan stage β prior (u.image (lagrangeChildMap j (stage.expansion.pivot β) right))
  let node := stageWord j (if right then rightPoint.val else left.val)
  change entryWordsFromLevels ((List.finRange j).map (traceLoweringDescriptor (stage.expansionTrace.label β).val) ++ tail)
    (rotateMask (lagrangeWidth (j + 1)) (finsetPositionMask u)
      (((stage.expansion.pivot β).val + 1 + right.toNat * lagrangeWidth j) % lagrangeWidth (j + 1))) dst ++
        [![1, dst, dst, stageFieldDegree j + 4, 0, stageFieldDegree j, stageModulus j, node]] =
    (entryStream step dst ++ [EntryInstruction.child dst j node]).map EntryInstruction.words
  rw [← finset_position_mask_child, entry_words_stagePlan stage β tail prior hp, List.map_append]
  rw [show stageFieldDegree j + 4 = stageFieldDegree (j + 1) by unfold stageFieldDegree; omega]
  rfl

private theorem decoded_lowering_descriptors {j : ℕ} (stage : TruncationStage j)
    (ρ : Fin stage.childLabels.count) :
    (((decodedNodeOfTrace stage ρ).lowerings.map (entryLoweringLevel j)).map EntryLevel.record) =
      (List.finRange j).map (traceLoweringDescriptor (stage.expansionTrace.label (stage.childTrace.label ρ).1).val) := by
  unfold decodedNodeOfTrace
  rcases stage.childTrace.label ρ with ⟨β, basis, left, right⟩
  simp only [List.map_ofFn, List.finRange]
  rfl

private theorem entry_words_terminalPlan {top jStar : ℕ} (depth : ℕ)
    {stages : TruncationStages jStar depth} (hvalid : TruncationStages.Valid depth stages)
    (trace : TruncationTrace jStar depth stages) (ν : Fin (2 ^ depth))
    (tail : List (Fin 6 → ℕ))
    (prior : Finset (Fin (lagrangeWidth (jStar + depth))) → EntryPlan top (jStar + depth))
    (hp : ∀ v dst, entryWordsFromLevels tail (finsetPositionMask v) dst = (entryStream (prior v) dst).map EntryInstruction.words)
    (u : Finset (Fin (lagrangeWidth jStar))) (dst : ℕ) :
    entryWordsFromLevels (((entryBranchLevels jStar depth (decodedPathOfTrace depth trace) ν).map EntryLevel.record) ++ tail)
      (finsetPositionMask u) dst = (entryStream (terminalPlan depth trace ν prior u) dst).map EntryInstruction.words := by
  induction depth generalizing tail with
  | zero => exact hp u dst
  | succ depth ih =>
    rcases stages with ⟨stage, stages⟩
    rcases trace with ⟨ρ, left, right⟩
    rcases hν : splitTerminalIndex depth ν with ⟨side, childIndex⟩
    simp only [decodedPathOfTrace, entryBranchLevels, hν, List.map_append, List.map_cons,
      List.append_assoc, List.cons_append, decoded_lowering_descriptors, terminalPlan]
    have hside : (if side then decodedPathOfTrace depth right else decodedPathOfTrace depth left) =
        decodedPathOfTrace depth (if side then right else left) := by cases side <;> rfl
    rw [hside]
    apply ih hvalid.2.2.2 _ childIndex
    exact entry_words_childPlan stage hvalid.2.1 hvalid.2.2.1 ρ side tail prior hp

/-- The branch descriptors obtained from the canonical decoded trace emit the exact
records of the path plan. The input mask is in the terminal's position coordinates. -/
theorem entry_words_path_entry_plan {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hvalid : construction.Valid)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar)))
    (dst : ℕ) :
    entryWordsFromLevels ((entryBranchLevels jStar (j - jStar)
      (decodedPathOfTrace (j - jStar) (construction.label η).val) ν).map EntryLevel.record)
         (entryMask u) dst = (entryStream (pathEntryPlan construction η ν u) dst).map EntryInstruction.words := by
  rw [entry_mask_eq_finset_position_mask]
  simpa only [pathEntryPlan, List.append_nil] using entry_words_terminalPlan (j - jStar) hvalid.1
    (construction.label η).val ν [] EntryPlan.query
    (fun v d => by rw [← entry_mask_eq_finset_position_mask]; rfl) u dst

set_option maxHeartbeats 1600000 in
open DesignPIR.Lib.Tables in
private theorem emit_entry_query_exec {W : ℕ} {x : Data 50}
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hfit : Fits W (x.regs streamNext + 8)) (hframeFit : Fits W (x.regs frame)) :
    ∃ y, ExecWithin W emitEntryQuery x y 26 ∧
      y.regs streamNext = x.regs streamNext + 8 ∧
      (∀ i : Fin 8, y.mem (x.regs streamNext + i.val) =
        (![0, x.regs dst, x.regs mask, 0, 0, 0, 0, 0] : Fin 8 → ℕ) i) ∧
      (if x.regs frameBase < x.regs frame then
        y.regs frame = x.regs frame - x.regs six ∧ y.regs running = x.regs running
      else y.regs frame = x.regs frame ∧ y.regs running = 0) ∧
      FrameWords x y (x.regs streamNext) 8 := by
  unfold emitEntryQuery
  wram_exec
  apply WP.name
  intro prep hprep
  have hPrepOne : prep.regs one = 1 := by rw [hprep]; exact hOne
  have hPrepCursor : prep.regs streamNext = x.regs streamNext := by rw [hprep]; rfl
  have hPrepMem : prep.mem = x.mem := by rw [hprep]; rfl
  obtain ⟨z, hz, hzNext, hzOut, hzFrame, hzRegs⟩ := emit_entry_record_exec hPrepOne
    (by rwa [hPrepCursor])
  apply WP.of_execWithin hz
  have hzReg (i : Fin 50) (hne : i ≠ streamNext) : z.regs i = prep.regs i := hzRegs i hne
  have hzBase : z.regs frameBase = x.regs frameBase := by rw [hzReg _ (by decide), hprep]; rfl
  have hzFp : z.regs frame = x.regs frame := by rw [hzReg _ (by decide), hprep]; rfl
  have hzRun : z.regs running = x.regs running := by rw [hzReg _ (by decide), hprep]; rfl
  have hzZero : z.regs zero = 0 := by rw [hzReg _ (by decide), hprep]; exact hZero
  have hzSix : z.regs six = x.regs six := by rw [hzReg _ (by decide), hprep]; rfl
  have hzNext' : z.regs streamNext = x.regs streamNext + 8 := hzNext.trans (by rw [hPrepCursor])
  have hm (i : Fin 8) : z.mem (x.regs streamNext + i.val) =
      (![0, x.regs dst, x.regs mask, 0, 0, 0, 0, 0] : Fin 8 → ℕ) i := by
    rw [← hPrepCursor, hzOut]
    fin_cases i <;> rw [hprep] <;> first | exact hZero | rfl
  have hf : FrameWords x z (x.regs streamNext) 8 := by
    intro p hp
    rw [hzFrame p (by rwa [hPrepCursor]), hPrepMem]
  unfold popEntryFrame
  by_cases hpop : x.regs frameBase < x.regs frame
  · have hn : Fits W (x.regs frame - x.regs six) := hframeFit.of_le (Nat.sub_le _ _)
    wram_exec [hzBase, hzFp, hzSix, hpop, hn]
    wram_simp [hzBase, hzFp, hzSix, hzRun, hzNext', hpop]
    exact ⟨hm, hf⟩
  · wram_exec [hzBase, hzFp, hzZero, hpop]
    wram_simp [hzBase, hzFp, hzZero, hzNext', hpop]
    exact ⟨hm, hf⟩

set_option maxHeartbeats 1000000 in
open DesignPIR.Lib.Tables in
private theorem generate_entry_query_step_exec {W : ℕ} {x : Data 50} (f : EntryGeneratorFrame)
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hframeFit : Fits W (x.regs frame + 5)) (hstreamFit : Fits W (x.regs streamNext + 8))
    (hend : x.regs levelEnd ≤ f.level)
    (hf : ∀ i : Fin 6, x.mem (x.regs frame + i.val) = f.words i) :
    ∃ y, ExecWithin W generateEntryStep x y 40 ∧ y.regs streamNext = x.regs streamNext + 8 ∧
      (∀ i : Fin 8, y.mem (x.regs streamNext + i.val) = (![0, f.destination, f.mask, 0, 0, 0, 0, 0] : Fin 8 → ℕ) i) ∧
      (if x.regs frameBase < x.regs frame then
        y.regs frame = x.regs frame - x.regs six ∧ y.regs running = x.regs running
      else y.regs frame = x.regs frame ∧ y.regs running = 0) ∧
      FrameWords x y (x.regs streamNext) 8 := by
  obtain ⟨z, hz, hzFields, hzMem, hzRegs⟩ := read_entry_frame_exec f hOne hframeFit hf
  have hguard : ¬(Cond.lt level levelEnd).Holds z := by
    have hl : z.regs level = f.level := congrArg EntryGeneratorFrame.level hzFields
    rw [Cond.holds_lt, hl, hzRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact not_lt_of_ge hend
  have hnext : z.regs streamNext = x.regs streamNext :=
    hzRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hframe : z.regs frame = x.regs frame :=
    hzRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y, hy, hyNext, hyWords, hyPop, hyMem⟩ := emit_entry_query_exec
    ((hzRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hOne)
    ((hzRegs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hZero)
    (by rwa [hnext]) (by rw [hframe]; exact hframeFit.of_le (Nat.le_add_right _ _))
  refine ⟨y, hz.seq (ExecWithin.branch_neg hguard hy), hyNext.trans (by rw [hnext]), ?_, ?_, ?_⟩
  · have hm : z.regs mask = f.mask := congrArg EntryGeneratorFrame.mask hzFields
    have hd : z.regs dst = f.destination := congrArg EntryGeneratorFrame.destination hzFields
    rwa [hnext, hm, hd] at hyWords
  · rw [hframe, hzRegs frameBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzRegs six (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hzRegs running (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at hyPop
    exact hyPop
  · intro p hp
    rw [hyMem p (by rwa [hnext]), hzMem]

set_option maxHeartbeats 1000000 in
open DesignPIR.Lib.Tables in
/-- With an empty descriptor block the generator emits exactly one oracle query. -/
theorem entry_generator_empty_levels_exec {W : ℕ} {x : Data 50}
    (hOne : x.regs one = 1) (hZero : x.regs zero = 0)
    (hEmpty : x.regs levelEnd = x.regs levelBase)
    (hFrameFit : Fits W (x.regs frameBase + 5)) (hStreamFit : Fits W (x.regs streamBase + 8)) :
    ∃ y, ExecWithin W entryGeneratorFromLevelsCode x y 65 ∧
      y.regs streamNext = x.regs streamBase + 8 ∧
      (∀ i : Fin 8, y.mem (x.regs streamBase + i.val) =
        (![0, 0, x.regs inputMask, 0, 0, 0, 0, 0] : Fin 8 → ℕ) i) ∧
      EntryFrame (x.regs frameBase) 6 (x.regs streamBase) 8 x y := by
  unfold entryGeneratorFromLevelsCode initializeEntryGenerator
  wram_exec [hZero]
  apply WP.name
  intro prep hPrep
  have hpOne : prep.regs one = 1 := by rw [hPrep]; exact hOne
  have hpFp : prep.regs frame = x.regs frameBase := by rw [hPrep]; rfl
  have hpMem : prep.mem = x.mem := by rw [hPrep]; rfl
  obtain ⟨z, hz, hzFrame, hzMem, hzRegs⟩ := write_entry_frame_exec hpOne (by rwa [hpFp])
  apply WP.of_execWithin hz
  wram_exec [hzRegs one (by decide), hpOne]
  apply WP.name
  intro setup hSetup
  let f : EntryGeneratorFrame := ⟨x.regs levelBase, x.regs inputMask, 0, 0, 0, 0⟩
  have hfields : entryFrameRegs prep = f := by rw [hPrep]; rfl
  have hsMem : setup.mem = z.mem := by rw [hSetup]; rfl
  have hsRegs (i : Fin 50) (hr : i ≠ running) (ha : i ≠ addr) : setup.regs i = prep.regs i := by
    rw [hSetup, Data.set_regs_of_ne hr, hzRegs i ha]
  have hsOne : setup.regs one = 1 := (hsRegs _ (by decide) (by decide)).trans hpOne
  have hsZero : setup.regs zero = 0 := by rw [hsRegs _ (by decide) (by decide), hPrep]; exact hZero
  have hsEnd : setup.regs levelEnd = f.level := by rw [hsRegs _ (by decide) (by decide), hPrep]; exact hEmpty
  have hsFrame : setup.regs frame = x.regs frameBase := (hsRegs _ (by decide) (by decide)).trans hpFp
  have hsBase : setup.regs frameBase = x.regs frameBase := by rw [hsRegs _ (by decide) (by decide), hPrep]; rfl
  have hsStream : setup.regs streamNext = x.regs streamBase := by rw [hsRegs _ (by decide) (by decide), hPrep]; rfl
  have hsRun : setup.regs running = 1 := by rw [hSetup]; exact Data.set_regs_self ..
  have hsFields (i : Fin 6) : setup.mem (setup.regs frame + i.val) = f.words i := by
    rw [hsMem, hsFrame, ← hpFp, hzFrame, hfields]
  obtain ⟨y, hy, hyNext, hyWords, hyPop, hyMem⟩ := generate_entry_query_step_exec f hsOne hsZero
    (by rwa [hsFrame]) (by rwa [hsStream]) hsEnd.le hsFields
  have hrun : (Cond.lt zero running).Holds setup := by rw [Cond.holds_lt, hsZero, hsRun]; decide
  have hyRun : y.regs running = 0 := by
    rw [hsBase, hsFrame, ite_eq_right (Nat.lt_irrefl _)] at hyPop
    exact hyPop.2
  have hstop : ¬(Cond.lt zero running).Holds y := by
    rw [Cond.holds_lt, hyRun]
    exact Nat.not_lt_zero _
  apply WP.of_execWithin (ExecWithin.loop_once hrun hy hstop)
  refine ⟨by omega, hyNext.trans (by rw [hsStream]), ?_, ?_⟩
  · rw [hsStream] at hyWords
    exact hyWords
  · intro p hp hps
    rw [hyMem p (by rwa [hsStream]), hsMem, hzMem p (by rwa [hpFp]), hpMem]

private abbrev generatorStableRegister (i : Fin 50) : Prop :=
  i.val < 9 ∨ i.val = 10 ∨ 27 ≤ i.val ∧ i.val < 34

private theorem generate_entry_step_preserves {i : Fin 50} (hi : generatorStableRegister i) :
    generateEntryStep.Preserves i := by
  unfold generateEntryStep generateEntryChild generateEntryLower generateEntryTerm entryHighestBit entryBitSearchStep
    readEntryFrame readEntryLevel writeEntryFrame pushEntryFrame popEntryFrame skipEntryLevel emitEntryQuery emitEntryAndResumeLower emitEntryRecord
  simp only [Code.Preserves, Op.dest]
  unfold generatorStableRegister at hi
  repeat' constructor
  all_goals
    first
    | apply Code.preserves_rename_of_forall_ne
      intro j he
      have e := congrArg Fin.val he
      fin_cases j <;> norm_num [entryGeneratorRotateBank] at e <;> omega
    | intro he
      first
      | contradiction
      | have e := congrArg Fin.val (Option.some.inj he)
        norm_num [addr, frame, level, mask, dst, phase, pending, selected, tag, argA, argB,
          degree, modulus, point, streamNext, running, width, aux, tmp, argC, entryGeneratorRotateBank] at e
        omega

private theorem read_entry_level_exec {W : ℕ} {x : Data 50} (row : EntryLevel)
    (hone : x.regs one = 1) (hfit : Fits W (x.regs level + 5))
    (hdata : ∀ i : Fin 6, x.mem (x.regs level + i.val) = row.record i) :
    ∃ y, ExecWithin W readEntryLevel x y 12 ∧
      y.regs tag = row.tag ∧ y.regs argA = row.argA ∧ y.regs argB = row.argB ∧
      y.regs degree = row.degree ∧ y.regs modulus = row.modulus ∧ y.regs point = row.point ∧ y.mem = x.mem ∧
      (∀ i : Fin 50, i ≠ addr → i ≠ tag → i ≠ argA → i ≠ argB → i ≠ degree → i ≠ modulus →
        i ≠ point → y.regs i = x.regs i) := by
  have hf (i : ℕ) (hi : i ≤ 5) : Fits W (x.regs level + i) := hfit.of_le (by omega)
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  have h3 := hf 3 (by decide)
  have h4 := hf 4 (by decide)
  have m0 : x.mem (x.regs level) = row.tag := hdata 0
  have m1 : x.mem (x.regs level + 1) = row.argA := hdata 1
  have m2 : x.mem (x.regs level + 2) = row.argB := hdata 2
  have m3 : x.mem (x.regs level + 3) = row.degree := hdata 3
  have m4 : x.mem (x.regs level + 4) = row.modulus := hdata 4
  have m5 : x.mem (x.regs level + 5) = row.point := hdata 5
  unfold readEntryLevel
  wram_exec [hone, h1, h2, h3, h4, hfit, Nat.add_assoc]
  wram_simp [hone, m0, m1, m2, m3, m4, m5, Nat.add_assoc]
  intro i h0 h1 h2 h3 h4 h5 h6
  simp only [Data.set_regs_of_ne h0, Data.set_regs_of_ne h1, Data.set_regs_of_ne h2,
    Data.set_regs_of_ne h3, Data.set_regs_of_ne h4, Data.set_regs_of_ne h5, Data.set_regs_of_ne h6]

private def entryWordCalls : List (Fin 8 → ℕ) → ℕ
  | [] => 0
  | x :: xs => (if x 0 = 0 then 1 else 0) + entryWordCalls xs

private theorem entry_word_calls_append (a b : List (Fin 8 → ℕ)) :
    entryWordCalls (a ++ b) = entryWordCalls a + entryWordCalls b := by
  induction a with
  | nil => simp [entryWordCalls]
  | cons ins tail ih => simp only [List.cons_append, entryWordCalls, ih, Nat.add_assoc]

private theorem entry_word_calls_flatMap_const {α : Type*} (a : List α) (f : α → List (Fin 8 → ℕ))
    (m : ℕ) (h : ∀ i, entryWordCalls (f i) = m) :
    entryWordCalls (a.flatMap f) = a.length * m := by
  induction a with
  | nil => simp only [List.flatMap_nil, entryWordCalls, List.length_nil, Nat.zero_mul]
  | cons i a ih =>
    simp only [List.flatMap_cons, entry_word_calls_append, h, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

private theorem entry_words_from_levels_calls (levels : List (Fin 6 → ℕ)) (mask dst : ℕ) :
    entryWordCalls (entryWordsFromLevels levels mask dst) = entryLevelCalls levels := by
  induction levels generalizing mask dst with
  | nil => rfl
  | cons row rest ih =>
    rw [entryWordsFromLevels, entryLevelCalls]
    by_cases h0 : row 0 = 0
    · simpa only [ite_eq_left h0, ite_eq_left (by omega : row 0 ≤ 1)] using ih mask dst
    · rw [ite_eq_right h0]
      by_cases h1 : row 0 = 1
      · rw [ite_eq_left h1, ite_eq_left (by omega : row 0 ≤ 1), entry_word_calls_append, ih]
        rfl
      · rw [ite_eq_right h1, ite_eq_right (by omega : ¬row 0 ≤ 1),
          entry_word_calls_append, entry_word_calls_append, ih]
        rw [entry_word_calls_flatMap_const _ _ (entryLevelCalls rest)]
        · rw [Nat.succ_mul]
          have hclear : entryWordCalls [(![3, dst, 0, 0, 0, 0, 0, 0] : Fin 8 → ℕ)] = 0 := rfl
          rw [hclear, Nat.add_zero, Nat.add_comm]
        · intro i
          rw [entry_word_calls_append, ih]
          rfl

private theorem entry_word_calls_stream {top : ℕ} (stream : List (EntryInstruction top)) :
    entryWordCalls (stream.map EntryInstruction.words) = entryStreamQueries stream := by
  induction stream with
  | nil => rfl
  | cons ins tail ih =>
    rw [List.map_cons, entryWordCalls, entryStreamQueries, ih]
    cases ins <;> rfl

private theorem entry_level_count_eq (bottom depth : ℕ) :
    entryLevelCount bottom depth = depth + loweringCount bottom depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => rw [entryLevelCount, ih, loweringCount]; omega

/-- The depth-first traversal needs a linear number of state transitions per descriptor
level and oracle call for a branch of the canonical trace. -/
theorem entry_path_generator_iterations_le {j jStar : ℕ} {labels : TruncationLabels j jStar}
    (construction : TruncationConstruction labels) (hvalid : construction.Valid)
    (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar)) (u : Finset (Fin (lagrangeWidth jStar))) :
    let top := jStar + (j - jStar)
    let branch := (j - jStar) + loweringCount jStar (j - jStar)
    let levels := (entryBranchLevels jStar (j - jStar)
      (decodedPathOfTrace (j - jStar) (construction.label η).val) ν).map EntryLevel.record
    entryLevelIterations levels ≤ (3 * branch + 1) * (2 * top) ^ (top ^ 2 / 2) := by
  intro top branch levels
  have hshape := entry_path_shape_of_trace (j - jStar) (construction.label η).val
  have hlen : levels.length = branch := by
    have hlen := entry_branch_levels_length hshape (show Fin (2 ^ (j - jStar)) from ν)
    simpa only [levels, branch, List.length_map, entry_level_count_eq] using hlen
  have hcalls : entryLevelCalls levels = (pathEntryPlan construction η ν u).calls := by
    rw [← entry_words_from_levels_calls levels (entryMask u) 0,
      entry_words_path_entry_plan construction hvalid η ν u 0,
      entry_word_calls_stream, entry_stream_queries]
  have hbound : (pathEntryPlan construction η ν u).calls ≤ (2 * top) ^ (top ^ 2 / 2) :=
    calls_terminalPlan_query_le (j - jStar) (construction.label η).val ν u
  calc
    _ ≤ (3 * levels.length + 1) * entryLevelCalls levels := entry_level_iterations_le levels
    _ ≤ _ := by rw [hlen, hcalls]; exact Nat.mul_le_mul_left _ hbound

open DesignPIR.Lib.Tables in
private theorem skip_entry_level_exec {W : ℕ} {x : Data 50}
    (hOne : x.regs one = 1) (hSix : x.regs six = 6)
    (hNext : Fits W (x.regs level + 6)) (hFrame : Fits W (x.regs frame + 5)) :
    ∃ y, ExecWithin W skipEntryLevel x y 13 ∧
      (∀ i : Fin 6, y.mem (x.regs frame + i.val) = ({ entryFrameRegs x with
        level := x.regs level + 6 }).words i) ∧ FrameWords x y (x.regs frame) 6 ∧
      (∀ i : Fin 50, i ≠ addr → i ≠ level → y.regs i = x.regs i) := by
  let prep := x.set level (x.regs level + 6)
  have hp : ExecWithin W (.op (.bin .add level level six)) x prep 1 := by
    have hfit : Fits W (BinOp.add.eval (x.regs level) (x.regs six)) := by
      change Fits W (x.regs level + x.regs six)
      rwa [hSix]
    have e := ExecWithin.bin (d := level) hfit
    change ExecWithin W (.op (.bin .add level level six)) x
      (x.set level (x.regs level + x.regs six)) 1 at e
    rwa [hSix] at e
  have pf : prep.regs frame = x.regs frame := rfl
  obtain ⟨y, hy, hyFields, hyFrame, hyRegs⟩ := write_entry_frame_exec (x := prep) hOne (by rwa [pf])
  refine ⟨y, hp.seq hy, ?_, ?_, ?_⟩
  · rwa [pf, show entryFrameRegs prep = { entryFrameRegs x with level := x.regs level + 6 } from rfl] at hyFields
  · exact hyFrame
  · intro i hi hj
    exact (hyRegs i hi).trans (Data.set_regs_of_ne hj _)

open DesignPIR.Lib.Tables in
private theorem push_entry_frame_exec {W : ℕ} {x : Data 50}
    (hOne : x.regs one = 1) (hSix : x.regs six = 6) (hZero : x.regs zero = 0)
    (hNext : Fits W (x.regs level + 6)) (hFrame : Fits W (x.regs frame + 6 + 5)) :
    ∃ y, ExecWithin W pushEntryFrame x y 17 ∧ y.regs frame = x.regs frame + 6 ∧
      (∀ i : Fin 6, y.mem (x.regs frame + 6 + i.val) =
        (EntryGeneratorFrame.mk (x.regs level + 6) (x.regs mask) (x.regs dst) 0 0 0).words i) ∧
      FrameWords x y (x.regs frame + 6) 6 ∧
      (∀ i : Fin 50, i ≠ addr → i ≠ frame → i ≠ level → i ≠ phase → i ≠ pending →
        i ≠ selected → y.regs i = x.regs i) := by
  have hfit := hFrame.of_le (show x.regs frame + 6 ≤ x.regs frame + 6 + 5 by omega)
  unfold pushEntryFrame
  wram_exec [hSix, hZero, hNext, hfit]
  apply WP.name
  intro prep hprep
  have hpf : prep.regs frame = x.regs frame + 6 := by rw [hprep]; rfl
  have hpo : prep.regs one = 1 := by rw [hprep]; exact hOne
  obtain ⟨y, hy, hyFields, hyFrame, hyRegs⟩ := write_entry_frame_exec hpo (by rwa [hpf])
  apply WP.of_execWithin hy
  refine ⟨by omega, (hyRegs _ (by decide)).trans hpf, ?_, ?_, ?_⟩
  · rw [hpf, show entryFrameRegs prep = ⟨x.regs level + 6, x.regs mask, x.regs dst, 0, 0, 0⟩ from by
      rw [hprep]; rfl] at hyFields
    exact hyFields
  · rw [hpf] at hyFrame
    rw [hprep] at hyFrame
    exact hyFrame
  · intro i ha hf hl hp hn hs
    rw [hyRegs i ha, hprep, Data.set_regs_of_ne hs, Data.set_regs_of_ne hn, Data.set_regs_of_ne hp,
      Data.set_regs_of_ne hl, Data.set_regs_of_ne hf]

private def entryQueryWords (mask dst : ℕ) : Fin 8 → ℕ := ![0, dst, mask, 0, 0, 0, 0, 0]

private def entryChildWords (row : Fin 6 → ℕ) (dst : ℕ) : Fin 8 → ℕ :=
  ![1, dst, dst, row 3 + 4, 0, row 3, row 4, row 5]

private def entryClearWords (dst : ℕ) : Fin 8 → ℕ := ![3, dst, 0, 0, 0, 0, 0, 0]

private def entryHornerWords (row : Fin 6 → ℕ) (dst : ℕ) (selected : Bool) : Fin 8 → ℕ :=
  ![2, dst, dst + 2, selected.toNat, dst + 1, row 3, row 4, row 5]

private def entryLoweringTerms (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (mask dst pending : ℕ) :
    List (Fin 8 → ℕ) :=
  (descendingEntryBits pending).flatMap fun i =>
    entryWordsFromLevels tail (mask ||| (1 <<< i)) (dst + 2) ++
      [entryHornerWords row dst ((row 2).testBit i)]

/-- A pending operation in the depth-first stream traversal. -/
private inductive EntryGeneratorJob where
  | descend (levels : List (Fin 6 → ℕ)) (mask dst : ℕ)
  | finishChild (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (mask dst : ℕ)
  | finishBase (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (mask dst : ℕ)
  | terms (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (mask dst pending : ℕ) (selected : Bool)
  | finishTerm (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (mask dst pending : ℕ) (selected : Bool)

private def EntryGeneratorJob.words : EntryGeneratorJob → List (Fin 8 → ℕ)
  | .descend levels mask dst => entryWordsFromLevels levels mask dst
  | .finishChild row _ _ dst => [entryChildWords row dst]
  | .finishBase row tail mask dst => entryClearWords dst :: entryLoweringTerms row tail mask dst (row 1)
  | .terms row tail mask dst pending _ => entryLoweringTerms row tail mask dst pending
  | .finishTerm row tail mask dst pending selected =>
    entryHornerWords row dst selected :: entryLoweringTerms row tail mask dst pending

private def EntryGeneratorJob.iterations : EntryGeneratorJob → ℕ
  | .descend levels _ _ => entryLevelIterations levels
  | .finishChild _ _ _ _ => 1
  | .finishBase row tail _ _ => (descendingEntryBits (row 1)).length * (entryLevelIterations tail + 2) + 2
  | .terms _ tail _ _ pending _ => (descendingEntryBits pending).length * (entryLevelIterations tail + 2) + 1
  | .finishTerm _ tail _ _ pending _ => (descendingEntryBits pending).length * (entryLevelIterations tail + 2) + 2

private def EntryGeneratorJob.step : EntryGeneratorJob → List (Fin 8 → ℕ) × List EntryGeneratorJob
  | .descend [] mask dst => ([entryQueryWords mask dst], [])
  | .descend (row :: tail) mask dst =>
    if row 0 = 0 then ([], [.descend tail mask dst])
    else if row 0 = 1 then
      ([], [.descend tail (rotateMask (row 1) mask (row 2)) dst, .finishChild row tail mask dst])
    else ([], [.descend tail mask (dst + 1), .finishBase row tail mask dst])
  | .finishChild row _ _ dst => ([entryChildWords row dst], [])
  | .finishBase row tail mask dst => ([entryClearWords dst], [.terms row tail mask dst (row 1) false])
  | .terms row tail mask dst pending _ =>
    if pending = 0 then ([], [])
    else
      let i := pending.log2
      ([], [.descend tail (mask ||| (1 <<< i)) (dst + 2),
        .finishTerm row tail mask dst (pending % 2 ^ i) ((row 2).testBit i)])
  | .finishTerm row tail mask dst pending selected =>
    ([entryHornerWords row dst selected], [.terms row tail mask dst pending selected])

private theorem entry_generator_job_step_words (job : EntryGeneratorJob) :
    job.words = job.step.1 ++ job.step.2.flatMap EntryGeneratorJob.words := by
  cases job with
  | descend levels mask dst =>
    cases levels with
    | nil => rfl
    | cons row tail =>
      by_cases h0 : row 0 = 0
      · simp only [EntryGeneratorJob.words, EntryGeneratorJob.step, entryWordsFromLevels, ite_eq_left h0,
          List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      · by_cases h1 : row 0 = 1
        · simp only [EntryGeneratorJob.words, EntryGeneratorJob.step, entryWordsFromLevels, ite_eq_right h0,
            ite_eq_left h1, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rfl
        · simp only [EntryGeneratorJob.words, EntryGeneratorJob.step, entryWordsFromLevels, ite_eq_right h0,
            ite_eq_right h1, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [List.append_assoc]
          rfl
  | finishChild => rfl
  | finishBase row tail mask dst => simp only [EntryGeneratorJob.words, EntryGeneratorJob.step, List.cons_append,
      List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  | terms row tail mask dst pending selected =>
    simp only [EntryGeneratorJob.words, EntryGeneratorJob.step, entryLoweringTerms]
    split
    · rename_i h
      rw [descendingEntryBits, dite_eq_left h]
      rfl
    · rename_i h
      rw [descendingEntryBits, dite_eq_right h]
      simp only [List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, EntryGeneratorJob.words]
      rw [List.append_assoc]
      rfl
  | finishTerm row tail mask dst pending selected => simp only [EntryGeneratorJob.words, EntryGeneratorJob.step,
      List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem entry_generator_job_step_iterations (job : EntryGeneratorJob) :
    job.iterations = (job.step.2.map EntryGeneratorJob.iterations).sum + 1 := by
  cases job with
  | descend levels mask dst =>
    cases levels with
    | nil => rfl
    | cons row tail =>
      by_cases h0 : row 0 = 0
      · simp only [EntryGeneratorJob.iterations, EntryGeneratorJob.step, entryLevelIterations, ite_eq_left h0,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      · by_cases h1 : row 0 = 1
        · simp only [EntryGeneratorJob.iterations, EntryGeneratorJob.step, entryLevelIterations, ite_eq_right h0,
            ite_eq_left h1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]
        · simp only [EntryGeneratorJob.iterations, EntryGeneratorJob.step, entryLevelIterations, ite_eq_right h0,
            ite_eq_right h1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          ring
  | finishChild => rfl
  | finishBase row tail mask dst =>
    simp only [EntryGeneratorJob.iterations, EntryGeneratorJob.step, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]
  | terms row tail mask dst pending selected =>
    simp only [EntryGeneratorJob.iterations, EntryGeneratorJob.step]
    split
    · rename_i h
      rw [descendingEntryBits, dite_eq_left h]
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, List.map_nil, List.sum_nil]
    · rename_i h
      have hl : (descendingEntryBits pending).length = (descendingEntryBits (pending % 2 ^ pending.log2)).length + 1 := by
        conv_lhs => rw [descendingEntryBits, dite_eq_right h, List.length_cons]
      simp only [hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, EntryGeneratorJob.iterations]
      ring
  | finishTerm row tail mask dst pending selected =>
    simp only [EntryGeneratorJob.iterations, EntryGeneratorJob.step, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.add_assoc]

private def EntryGeneratorJob.levels : EntryGeneratorJob → List (Fin 6 → ℕ)
  | .descend levels _ _ => levels
  | .finishChild row tail _ _ | .finishBase row tail _ _ | .terms row tail _ _ _ _ |
    .finishTerm row tail _ _ _ _ => row :: tail

private def EntryGeneratorJob.frameAt (finish : ℕ) : EntryGeneratorJob → EntryGeneratorFrame
  | .descend levels mask dst => ⟨finish - 6 * levels.length, mask, dst, 0, 0, 0⟩
  | .finishChild _ tail mask dst => ⟨finish - 6 * (tail.length + 1), mask, dst, 1, 0, 0⟩
  | .finishBase row tail mask dst => ⟨finish - 6 * (tail.length + 1), mask, dst, 1, row 1, 0⟩
  | .terms _ tail mask dst pending selected =>
    ⟨finish - 6 * (tail.length + 1), mask, dst, 2, pending, selected.toNat⟩
  | .finishTerm _ tail mask dst pending selected =>
    ⟨finish - 6 * (tail.length + 1), mask, dst, 3, pending, selected.toNat⟩

private def entryGeneratorWork (jobs : List EntryGeneratorJob) : ℕ :=
  (jobs.map EntryGeneratorJob.iterations).sum

private theorem entry_generator_work_step (job : EntryGeneratorJob) (jobs : List EntryGeneratorJob) :
    entryGeneratorWork (job :: jobs) = entryGeneratorWork (job.step.2 ++ jobs) + 1 := by
  simp only [entryGeneratorWork, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
    entry_generator_job_step_iterations job]
  omega

private theorem entry_generator_loop_of_step {W stepCost : ℕ}
    (I : List EntryGeneratorJob → List (Fin 8 → ℕ) → Data 50 → Prop)
    (hRunning : ∀ jobs emitted x, I jobs emitted x → ((Cond.lt zero running).Holds x ↔ jobs ≠ []))
    (hStep : ∀ job jobs emitted x, I (job :: jobs) emitted x →
      ∃ y, ExecWithin W generateEntryStep x y stepCost ∧ I (job.step.2 ++ jobs) (emitted ++ job.step.1) y)
    (jobs : List EntryGeneratorJob) (emitted : List (Fin 8 → ℕ)) (x : Data 50) (hx : I jobs emitted x) :
    ∃ y, ExecWithin W (.loop (.lt zero running) generateEntryStep) x y
        (entryGeneratorWork jobs * (stepCost + 2) + 2) ∧
      I [] (emitted ++ jobs.flatMap EntryGeneratorJob.words) y := by
  induction hwork : entryGeneratorWork jobs using Nat.strong_induction_on generalizing jobs emitted x with
  | _ work ih =>
    cases jobs with
    | nil =>
      have hs : ¬(Cond.lt zero running).Holds x := fun h => (hRunning _ _ _ hx).mp h rfl
      exact ⟨x, (ExecWithin.loop_exit hs).mono (Nat.le_add_left _ _), by simpa using hx⟩
    | cons job jobs =>
      obtain ⟨z, hz, hzi⟩ := hStep job jobs emitted x hx
      have hnext : entryGeneratorWork (job.step.2 ++ jobs) < work := by
        rw [entry_generator_work_step] at hwork
        omega
      obtain ⟨y, hy, hyI⟩ := ih _ hnext _ _ _ hzi rfl
      have hr := (hRunning _ _ _ hx).mpr (by simp)
      refine ⟨y, (ExecWithin.loop_iter hr hz hy).mono ?_, ?_⟩
      · rw [← hwork, entry_generator_work_step, Nat.add_mul, Nat.one_mul]
        omega
      · simpa only [List.flatMap_cons, List.flatMap_append, entry_generator_job_step_words job, List.append_assoc] using hyI

private def entryRecordsAt {n : ℕ} (x : Data 50) (base : ℕ) (rows : List (Fin n → ℕ)) : Prop :=
  ∀ (i : Fin rows.length) (k : Fin n), x.mem (base + n * i.val + k.val) = rows.get i k

private theorem entry_records_at_append {n : ℕ} {x : Data 50} {base : ℕ} {a b : List (Fin n → ℕ)}
    (ha : entryRecordsAt x base a) (hb : entryRecordsAt x (base + n * a.length) b) :
    entryRecordsAt x base (a ++ b) := by
  intro i k
  have hi : i.val < a.length + b.length := by simpa only [List.length_append] using i.isLt
  by_cases h : i.val < a.length
  · have hget : (a ++ b).get i = a.get ⟨i.val, h⟩ := by
      exact List.getElem_append_left h
    rw [hget]
    exact ha ⟨i.val, h⟩ k
  · let l : Fin b.length := ⟨i.val - a.length, by omega⟩
    have hget : (a ++ b).get i = b.get l := by
      exact List.getElem_append_right (Nat.le_of_not_gt h)
    rw [hget]
    have he : l.val + a.length = i.val := by dsimp only [l]; omega
    have hal := congrArg (fun t => n * t) he
    rw [Nat.mul_add] at hal
    have hadd : base + n * a.length + n * l.val + k.val = base + n * i.val + k.val := by omega
    exact hadd ▸ hb l k

private structure EntryGeneratorLayout where
  top : ℕ
  descriptors : List (Fin 6 → ℕ)
  descriptorBase : ℕ
  frameBase : ℕ
  streamBase : ℕ
  streamWords : ℕ

private def EntryGeneratorLayout.descriptorEnd (layout : EntryGeneratorLayout) : ℕ :=
  layout.descriptorBase + 6 * layout.descriptors.length

private def EntryGeneratorLayout.frameWords (layout : EntryGeneratorLayout) : ℕ :=
  6 * (layout.descriptors.length + 1)

private structure EntryGeneratorLayout.IsValid (W : ℕ) (layout : EntryGeneratorLayout) : Prop where
  width : lagrangeWidth layout.top < W
  stageWidth : layout.top + 1 < W
  slots : Fits W (2 * layout.descriptors.length + 2)
  descriptorEnd : Fits W layout.descriptorEnd
  frameEnd : Fits W (layout.frameBase + layout.frameWords)
  streamEnd : Fits W (layout.streamBase + layout.streamWords)
  sepDescriptorFrame : DesignPIR.Lib.Tables.DisjointWords layout.descriptorBase
    (6 * layout.descriptors.length) layout.frameBase layout.frameWords
  sepDescriptorStream : DesignPIR.Lib.Tables.DisjointWords layout.descriptorBase
    (6 * layout.descriptors.length) layout.streamBase layout.streamWords
  sepFrameStream : DesignPIR.Lib.Tables.DisjointWords layout.frameBase layout.frameWords
    layout.streamBase layout.streamWords

private def entryGeneratorJobsAt (x : Data 50) (layout : EntryGeneratorLayout) (jobs : List EntryGeneratorJob) : Prop :=
  entryRecordsAt x layout.frameBase ((jobs.reverse.map (EntryGeneratorJob.frameAt layout.descriptorEnd)).map
    EntryGeneratorFrame.words)

private abbrev entryGeneratorReady := entryGeneratorReadyFor descendingEntryBits

private def EntryGeneratorJob.ready (W top : ℕ) : EntryGeneratorJob → Prop
  | .descend levels mask _ => entryGeneratorReady W top levels mask
  | .finishChild row _ _ _ => Fits W (row 3 + 4)
  | .finishBase row tail mask _ =>
    row 1 < 2 ^ (lagrangeWidth top) ∧ Fits W mask ∧
      ∀ i ∈ descendingEntryBits (row 1), entryGeneratorReady W top tail (mask ||| (1 <<< i))
  | .terms _ tail mask _ pending _ | .finishTerm _ tail mask _ pending _ =>
    pending < 2 ^ (lagrangeWidth top) ∧ Fits W mask ∧
      ∀ i ∈ descendingEntryBits pending, entryGeneratorReady W top tail (mask ||| (1 <<< i))

private def EntryGeneratorJob.tagCorrect : EntryGeneratorJob → Prop
  | .descend _ _ _ => True
  | .finishChild row _ _ _ => row 0 = 1
  | .finishBase row _ _ _ | .terms row _ _ _ _ _ | .finishTerm row _ _ _ _ _ =>
    row 0 ≠ 0 ∧ row 0 ≠ 1

private theorem entry_generator_job_step_tag (job : EntryGeneratorJob) (h : job.tagCorrect) :
    ∀ next ∈ job.step.2, next.tagCorrect := by
  intro next hn
  cases job with
  | descend levels mask dst =>
    cases levels with
    | nil => exact False.elim (List.not_mem_nil hn)
    | cons row tail =>
      by_cases h0 : row 0 = 0
      · simp only [EntryGeneratorJob.step, ite_eq_left h0, List.mem_singleton] at hn
        subst next
        trivial
      · by_cases h1 : row 0 = 1
        · simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_left h1, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · trivial
          · exact h1
        · simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_right h1, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · trivial
          · exact ⟨h0, h1⟩
  | finishChild => exact False.elim (List.not_mem_nil hn)
  | finishBase row tail mask dst =>
    simp only [EntryGeneratorJob.step, List.mem_singleton] at hn
    subst next
    exact h
  | terms row tail mask dst pending selected =>
    by_cases hz : pending = 0
    · simp only [EntryGeneratorJob.step, ite_eq_left hz, List.not_mem_nil] at hn
    · simp only [EntryGeneratorJob.step, ite_eq_right hz, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · trivial
      · exact h
  | finishTerm row tail mask dst pending selected =>
    simp only [EntryGeneratorJob.step, List.mem_singleton] at hn
    subst next
    exact h

private structure EntryGeneratorState (W : ℕ) (layout : EntryGeneratorLayout) (jobs : List EntryGeneratorJob)
    (emitted : List (Fin 8 → ℕ)) (x : Data 50) : Prop where
  top_eq : x.regs top = layout.top
  frame_base_eq : x.regs frameBase = layout.frameBase
  stream_base_eq : x.regs streamBase = layout.streamBase
  level_base_eq : x.regs levelBase = layout.descriptorBase
  level_end_eq : x.regs levelEnd = layout.descriptorEnd
  running_eq : x.regs running = if jobs.isEmpty then 0 else 1
  frame_eq : x.regs frame = layout.frameBase + 6 * (jobs.length - 1)
  stream_eq : x.regs streamNext = layout.streamBase + 8 * emitted.length
  constants : x.regs one = 1 ∧ x.regs zero = 0 ∧ x.regs two = 2 ∧ x.regs four = 4 ∧ x.regs six = 6
  descriptors_at : entryRecordsAt x layout.descriptorBase layout.descriptors
  frames_at : entryGeneratorJobsAt x layout jobs
  emitted_at : entryRecordsAt x layout.streamBase emitted
  stream_bound : 8 * (emitted.length + (jobs.flatMap EntryGeneratorJob.words).length) ≤ layout.streamWords
  ordered_levels : jobs.Pairwise (fun a b => a.levels.length < b.levels.length)
  suffix_levels : ∀ job ∈ jobs, job.levels <:+ layout.descriptors
  ready : ∀ job ∈ jobs, job.ready W layout.top
  tags : ∀ job ∈ jobs, job.tagCorrect
  dst_bound : ∀ job ∈ jobs, (job.frameAt layout.descriptorEnd).destination ≤
    2 * (layout.descriptors.length - job.levels.length)

set_option maxHeartbeats 1000000 in
open DesignPIR.Lib.Tables in
private theorem emit_entry_and_resume_lower_exec {W : ℕ} {x : Data 50}
    (hOne : x.regs one = 1) (hTwo : x.regs two = 2)
    (hStream : Fits W (x.regs streamNext + 8)) (hFrame : Fits W (x.regs frame + 5))
    (hSep : DisjointWords (x.regs frame) 6 (x.regs streamNext) 8) :
    ∃ y, ExecWithin W emitEntryAndResumeLower x y 29 ∧ y.regs streamNext = x.regs streamNext + 8 ∧
      (∀ i : Fin 8, y.mem (x.regs streamNext + i.val) =
        (![x.regs tag, x.regs dst, x.regs argA, x.regs argB, x.regs argC, x.regs degree,
          x.regs modulus, x.regs point] : Fin 8 → ℕ) i) ∧
      (∀ i : Fin 6, y.mem (x.regs frame + i.val) = ({entryFrameRegs x with phase := 2}).words i) ∧
      EntryFrame (x.regs frame) 6 (x.regs streamNext) 8 x y ∧
      (∀ i : Fin 50, i ≠ streamNext → i ≠ phase → i ≠ addr → y.regs i = x.regs i) := by
  obtain ⟨z, hz, hzNext, hzRecord, hzMem, hzRegs⟩ := emit_entry_record_exec hOne hStream
  let a := z.set phase 2
  have ha : ExecWithin (B := Basis.standard) W (.op (.copy phase two)) z a 1 := by
    have e := ExecWithin.copy (B := Basis.standard) (w := W) (x := z) (d := phase) (s := two)
    rw [hzRegs two (by decide), hTwo] at e
    exact e
  have haFp : a.regs frame = x.regs frame := hzRegs frame (by decide)
  have haOne : a.regs one = 1 := (hzRegs one (by decide)).trans hOne
  obtain ⟨y, hy, hyFrame, hyMem, hyRegs⟩ := write_entry_frame_exec haOne (by rwa [haFp])
  refine ⟨y, hz.seq (ha.seq hy), (hyRegs _ (by decide)).trans hzNext, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hyMem _ (by rw [haFp]; exact outside_words_of_disjoint hSep i.isLt)]
    exact hzRecord i
  · have he : entryFrameRegs a = {entryFrameRegs x with phase := 2} := by
      change EntryGeneratorFrame.mk (z.regs level) (z.regs mask) (z.regs dst) 2
        (z.regs pending) (z.regs selected) = _
      rw [hzRegs level (by decide), hzRegs mask (by decide), hzRegs dst (by decide),
        hzRegs pending (by decide), hzRegs selected (by decide)]
      rfl
    rwa [haFp, he] at hyFrame
  · intro p hp hstream
    rw [hyMem p (by rwa [haFp])]
    exact hzMem p hstream
  · intro i hs hp ha'
    rw [hyRegs i ha']
    exact (Data.set_regs_of_ne hp _).trans (hzRegs i hs)

private theorem entry_generator_job_step_ready {W top : ℕ} (job : EntryGeneratorJob)
    (h : job.ready W top) : ∀ next ∈ job.step.2, next.ready W top := by
  intro next hn
  cases job with
  | descend levels mask dst =>
    cases levels with
    | nil => exact False.elim (List.not_mem_nil hn)
    | cons row tail =>
      change (if row 0 = 0 then entryGeneratorReady W top tail mask
        else if row 0 = 1 then _ else _) at h
      by_cases h0 : row 0 = 0
      · simp only [EntryGeneratorJob.step, ite_eq_left h0, List.mem_singleton] at hn
        subst next
        exact (ite_eq_left h0).mp h
      · rw [ite_eq_right h0] at h
        by_cases h1 : row 0 = 1
        · rw [ite_eq_left h1] at h
          simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_left h1, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · exact h.2.2.2.1
          · exact h.2.2.2.2
        · rw [ite_eq_right h1] at h
          simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_right h1, List.mem_cons, List.not_mem_nil, or_false] at hn
          rcases hn with rfl | rfl
          · exact h.2.2.1
          · exact ⟨h.1, h.2.1, h.2.2.2⟩
  | finishChild => exact False.elim (List.not_mem_nil hn)
  | finishBase row tail mask dst =>
    simp only [EntryGeneratorJob.step, List.mem_singleton] at hn
    subst next
    exact h
  | terms row tail mask dst pending selected =>
    have he := h.2.2
    by_cases hz : pending = 0
    · simp [EntryGeneratorJob.step, hz] at hn
    · rw [descendingEntryBits, dite_eq_right hz] at he
      simp only [EntryGeneratorJob.step, ite_eq_right hz, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact he _ List.mem_cons_self
      · exact ⟨(Nat.mod_le _ _).trans_lt h.1, h.2.1,
          fun i hi => he _ (List.mem_cons_of_mem _ hi)⟩
  | finishTerm row tail mask dst pending selected =>
    simp only [EntryGeneratorJob.step, List.mem_singleton] at hn
    subst next
    exact h

private theorem entry_generator_job_step_levels (job : EntryGeneratorJob) :
    job.step.2.Pairwise (fun a b => a.levels.length < b.levels.length) ∧
      ∀ next ∈ job.step.2, next.levels <:+ job.levels ∧
        (next.frameAt 0).destination ≤ (job.frameAt 0).destination + 2 * (job.levels.length - next.levels.length) := by
  cases job with
  | descend levels mask dst =>
    cases levels with
    | nil => simp [EntryGeneratorJob.step]
    | cons row tail =>
      by_cases h0 : row 0 = 0
      · simp only [EntryGeneratorJob.step, ite_eq_left h0, List.pairwise_singleton, true_and, List.mem_singleton]
        rintro next rfl
        exact ⟨by exact ⟨[row], rfl⟩, by simp [EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]⟩
      · by_cases h1 : row 0 = 1
        · simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_left h1, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
            false_implies, implies_true, true_and]
          refine ⟨⟨Nat.lt_succ_self _, List.Pairwise.nil⟩, ?_⟩
          rintro next (rfl | rfl)
          · exact ⟨by exact ⟨[row], rfl⟩, by simp [EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]⟩
          · simp [EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]
        · simp only [EntryGeneratorJob.step, ite_eq_right h0, ite_eq_right h1, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
            false_implies, implies_true, true_and]
          refine ⟨⟨Nat.lt_succ_self _, List.Pairwise.nil⟩, ?_⟩
          rintro next (rfl | rfl)
          · exact ⟨by exact ⟨[row], rfl⟩, by simp [EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]⟩
          · simp [EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]
  | finishChild => simp [EntryGeneratorJob.step]
  | finishBase =>
    simp [EntryGeneratorJob.step, EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]
  | terms row tail mask dst pending selected =>
    by_cases hz : pending = 0
    · simp [EntryGeneratorJob.step, hz]
    · simp only [EntryGeneratorJob.step, ite_eq_right hz, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        false_implies, implies_true, true_and]
      refine ⟨⟨Nat.lt_succ_self _, List.Pairwise.nil⟩, ?_⟩
      rintro next (rfl | rfl)
      · exact ⟨by exact ⟨[row], rfl⟩, by simp [EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]⟩
      · simp [EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]
  | finishTerm =>
    simp [EntryGeneratorJob.step, EntryGeneratorJob.frameAt, EntryGeneratorJob.levels]

private theorem entry_records_at_split {n : ℕ} {x : Data 50} {base : ℕ} {a b : List (Fin n → ℕ)}
    (h : entryRecordsAt x base (a ++ b)) : entryRecordsAt x base a ∧ entryRecordsAt x (base + n * a.length) b := by
  constructor
  · intro i k
    have he : i.val < (a ++ b).length := by simp only [List.length_append]; omega
    have hget : (a ++ b).get ⟨i.val, he⟩ = a.get i := List.getElem_append_left i.isLt
    exact (h ⟨i.val, he⟩ k).trans (congrFun hget k)
  · intro i k
    have he : a.length + i.val < (a ++ b).length := by
      rw [List.length_append]
      exact Nat.add_lt_add_left i.isLt _
    have hget : (a ++ b).get ⟨a.length + i.val, he⟩ = b.get i := by
      rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_append_right (Nat.le_add_right _ _)]
      congr
      omega
    have eq : base + n * (a.length + i.val) + k.val = base + n * a.length + n * i.val + k.val := by
      rw [Nat.mul_add]
      omega
    have hh := h ⟨a.length + i.val, he⟩ k
    rw [eq, hget] at hh
    exact hh

private def entryJobFrames (layout : EntryGeneratorLayout) (jobs : List EntryGeneratorJob) : List (Fin 6 → ℕ) :=
  (jobs.reverse.map (EntryGeneratorJob.frameAt layout.descriptorEnd)).map EntryGeneratorFrame.words

private theorem entry_job_frames_append (layout : EntryGeneratorLayout) (a b : List EntryGeneratorJob) :
    entryJobFrames layout (a ++ b) = entryJobFrames layout b ++ entryJobFrames layout a := by
  simp only [entryJobFrames, List.reverse_append, List.map_append]

private theorem entry_job_frames_length (layout : EntryGeneratorLayout) (jobs : List EntryGeneratorJob) :
    (entryJobFrames layout jobs).length = jobs.length := by
  simp only [entryJobFrames, List.length_map, List.length_reverse]

private theorem entry_generator_head_frame {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x}
    (h : EntryGeneratorState W layout (job :: jobs) emitted x) :
    ∀ k : Fin 6, x.mem (x.regs frame + k.val) = (job.frameAt layout.descriptorEnd).words k := by
  have hh := h.frames_at
  change entryRecordsAt x layout.frameBase (entryJobFrames layout ([job] ++ jobs)) at hh
  rw [entry_job_frames_append] at hh
  have header := (entry_records_at_split hh).2
  intro k
  have he : (0 : ℕ) < (entryJobFrames layout [job]).length := by simp only [entry_job_frames_length, List.length_singleton, Nat.zero_lt_one]
  have hs := header ⟨0, he⟩ k
  rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel]
  rw [entry_job_frames_length layout jobs] at hs
  change x.mem (layout.frameBase + 6 * jobs.length + 6 * 0 + k.val) = (job.frameAt layout.descriptorEnd).words k at hs
  simpa only [Nat.mul_zero, Nat.add_zero] using hs

private theorem entry_job_frame_bound {layout : EntryGeneratorLayout} {jobs : List EntryGeneratorJob}
    (hPair : jobs.Pairwise (fun a b => a.levels.length < b.levels.length))
    (hSuffix : ∀ j ∈ jobs, j.levels <:+ layout.descriptors) : jobs.length ≤ layout.descriptors.length + 1 := by
  have h : ∀ low (js : List EntryGeneratorJob),
      js.Pairwise (fun a b => a.levels.length < b.levels.length) →
      (∀ j ∈ js, low ≤ j.levels.length ∧ j.levels.length ≤ layout.descriptors.length) →
      js.length + low ≤ layout.descriptors.length + 1 ∨ js = [] := by
    intro low js
    induction js generalizing low with
    | nil => intro _ _; exact Or.inr rfl
    | cons j js ih =>
      intro hpair hrange
      have hlo := hrange j (List.mem_cons_self ..)
      have hp := List.pairwise_cons.mp hpair
      rcases ih (j.levels.length + 1) hp.2 (fun k hk =>
        ⟨hp.1 k hk, (hrange k (List.mem_cons_of_mem _ hk)).2⟩) with hcount | rfl
      · exact Or.inl (by simp only [List.length_cons]; omega)
      · exact Or.inl (by simp only [List.length_cons, List.length_nil]; omega)
  have hr := h 0 jobs hPair (fun j hj => ⟨Nat.zero_le _, (hSuffix j hj).length_le⟩)
  rcases hr with h | rfl
  · simpa only [Nat.add_zero] using h
  · simp

private structure EntryGeneratorEffect (layout : EntryGeneratorLayout) (job : EntryGeneratorJob)
    (jobs : List EntryGeneratorJob) (x y : Data 50) : Prop where
  fixed : ∀ i : Fin 50, generatorStableRegister i → y.regs i = x.regs i
  next_frame : y.regs frame = layout.frameBase + 6 * ((job.step.2 ++ jobs).length - 1)
  next_running : y.regs running = if (job.step.2 ++ jobs).isEmpty then 0 else 1
  stream_next : y.regs streamNext = x.regs streamNext + 8 * job.step.1.length
  new_frames : entryRecordsAt y (x.regs frame) (entryJobFrames layout job.step.2)
  new_records : entryRecordsAt y (x.regs streamNext) job.step.1
  frame : EntryFrame (x.regs frame) (6 * job.step.2.length) (x.regs streamNext) (8 * job.step.1.length) x y

open DesignPIR.Lib.Tables in
private theorem entry_generator_effect_state {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x y}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (e : EntryGeneratorEffect layout job jobs x y) :
    EntryGeneratorState W layout (job.step.2 ++ jobs) (emitted ++ job.step.1) y ∧
      EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamWords x y := by
  have hjobs : (job.step.2 ++ jobs).Pairwise (fun a b => a.levels.length < b.levels.length) := by
    obtain ⟨hn, hnLevels⟩ := entry_generator_job_step_levels job
    obtain ⟨ho, hsorted⟩ := List.pairwise_cons.mp h.ordered_levels
    exact List.pairwise_append.mpr ⟨hn, hsorted, fun a ha b hb => ((hnLevels a ha).1.length_le).trans_lt (ho b hb)⟩
  have hSuffix (j : EntryGeneratorJob) (hj : j ∈ job.step.2 ++ jobs) : j.levels <:+ layout.descriptors := by
    rcases List.mem_append.mp hj with hn | ht
    · exact ((entry_generator_job_step_levels job).2 j hn).1.trans (h.suffix_levels job (List.mem_cons_self ..))
    · exact h.suffix_levels j (List.mem_cons_of_mem _ ht)
  have hReady (j : EntryGeneratorJob) (hj : j ∈ job.step.2 ++ jobs) : j.ready W layout.top := by
    rcases List.mem_append.mp hj with hn | ht
    · exact entry_generator_job_step_ready job (h.ready job (List.mem_cons_self ..)) j hn
    · exact h.ready j (List.mem_cons_of_mem _ ht)
  have hTags (j : EntryGeneratorJob) (hj : j ∈ job.step.2 ++ jobs) : j.tagCorrect := by
    rcases List.mem_append.mp hj with hn | ht
    · exact entry_generator_job_step_tag job (h.tags job (List.mem_cons_self ..)) j hn
    · exact h.tags j (List.mem_cons_of_mem _ ht)
  have hDst (j : EntryGeneratorJob) (hj : j ∈ job.step.2 ++ jobs) :
      (j.frameAt layout.descriptorEnd).destination ≤ 2 * (layout.descriptors.length - j.levels.length) := by
    rcases List.mem_append.mp hj with hn | ht
    · have hd := ((entry_generator_job_step_levels job).2 j hn).2
      have he : (j.frameAt 0).destination = (j.frameAt layout.descriptorEnd).destination := by cases j <;> rfl
      have ho : (job.frameAt 0).destination = (job.frameAt layout.descriptorEnd).destination := by cases job <;> rfl
      have hl := ((entry_generator_job_step_levels job).2 j hn).1.length_le
      have hb := (h.suffix_levels job (List.mem_cons_self ..)).length_le
      have hOld := h.dst_bound job (List.mem_cons_self ..)
      omega
    · exact h.dst_bound j (List.mem_cons_of_mem _ ht)
  have hframeAddr : x.regs frame = layout.frameBase + 6 * jobs.length := by
    rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel]
  have hstreamAddr : x.regs streamNext = layout.streamBase + 8 * emitted.length := h.stream_eq
  have hFrameEnd : x.regs frame + 6 * job.step.2.length ≤ layout.frameBase + layout.frameWords := by
    have hc := entry_job_frame_bound hjobs hSuffix
    rw [List.length_append] at hc
    rw [hframeAddr, EntryGeneratorLayout.frameWords]
    omega
  have hStreamEnd : x.regs streamNext + 8 * job.step.1.length ≤ layout.streamBase + layout.streamWords := by
    have hb := h.stream_bound
    rw [List.flatMap_cons, entry_generator_job_step_words job, List.append_assoc, List.length_append] at hb
    rw [hstreamAddr]
    omega
  have frameOutside (p : ℕ) (hp : OutsideWords layout.frameBase layout.frameWords p) :
      OutsideWords (x.regs frame) (6 * job.step.2.length) p := by
    unfold OutsideWords at hp ⊢
    omega
  have streamOutside (p : ℕ) (hp : OutsideWords layout.streamBase layout.streamWords p) :
      OutsideWords (x.regs streamNext) (8 * job.step.1.length) p := by
    unfold OutsideWords at hp ⊢
    omega
  have hSepDescFrame : DisjointWords layout.frameBase layout.frameWords layout.descriptorBase
      (6 * layout.descriptors.length) := by
    have hs := hFit.sepDescriptorFrame
    unfold DisjointWords at hs ⊢
    omega
  have hSepDescStream : DisjointWords layout.streamBase layout.streamWords layout.descriptorBase
      (6 * layout.descriptors.length) := by
    have hs := hFit.sepDescriptorStream
    unfold DisjointWords at hs ⊢
    omega
  have hSepStreamFrame : DisjointWords layout.streamBase layout.streamWords layout.frameBase layout.frameWords := by
    have hs := hFit.sepFrameStream
    unfold DisjointWords at hs ⊢
    omega
  have hOuter : EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamWords x y := by
    intro p hp hs
    exact e.frame p (frameOutside p hp) (streamOutside p hs)
  refine ⟨⟨(e.fixed top (by decide)).trans h.top_eq, (e.fixed frameBase (by decide)).trans h.frame_base_eq,
    (e.fixed streamBase (by decide)).trans h.stream_base_eq, (e.fixed levelBase (by decide)).trans h.level_base_eq,
    (e.fixed levelEnd (by decide)).trans h.level_end_eq, e.next_running, e.next_frame, ?_, ?_, ?_, ?_, ?_, ?_,
    hjobs, hSuffix, hReady, hTags, hDst⟩, hOuter⟩
  · rw [e.stream_next, hstreamAddr, List.length_append, Nat.mul_add, Nat.add_assoc]
  · exact ⟨(e.fixed one (by decide)).trans h.constants.1, (e.fixed zero (by decide)).trans h.constants.2.1,
      (e.fixed two (by decide)).trans h.constants.2.2.1, (e.fixed four (by decide)).trans h.constants.2.2.2.1,
      (e.fixed six (by decide)).trans h.constants.2.2.2.2⟩
  · intro i k
    have hidx : 6 * i.val + k.val < 6 * layout.descriptors.length := by have := i.isLt; have := k.isLt; omega
    rw [Nat.add_assoc, hOuter _ (outside_words_of_disjoint hSepDescFrame hidx) (outside_words_of_disjoint hSepDescStream hidx), ← Nat.add_assoc]
    exact h.descriptors_at i k
  · change entryRecordsAt y layout.frameBase (entryJobFrames layout (job.step.2 ++ jobs))
    rw [entry_job_frames_append]
    apply entry_records_at_append
    · have hold := h.frames_at
      change entryRecordsAt x layout.frameBase (entryJobFrames layout ([job] ++ jobs)) at hold
      rw [entry_job_frames_append] at hold
      intro i k
      have hidx : 6 * i.val + k.val < 6 * jobs.length := by
        have hi : i.val < jobs.length := (entry_job_frames_length layout jobs) ▸ i.isLt
        have := k.isLt
        omega
      have hf : 6 * i.val + k.val < layout.frameWords := by
        have ho := entry_job_frame_bound h.ordered_levels h.suffix_levels
        rw [List.length_cons] at ho
        unfold EntryGeneratorLayout.frameWords
        omega
      have hs := outside_words_of_disjoint hSepStreamFrame hf
      rw [Nat.add_assoc, e.frame _ (Or.inl (by omega)) (streamOutside _ hs), ← Nat.add_assoc]
      exact (entry_records_at_split hold).1 i k
    · simpa only [hframeAddr, entry_job_frames_length] using e.new_frames
  · apply entry_records_at_append
    · intro i k
      have hidx : 8 * i.val + k.val < 8 * emitted.length := by have := i.isLt; have := k.isLt; omega
      have ho : 8 * i.val + k.val < layout.streamWords := by have := h.stream_bound; omega
      have hf := outside_words_of_disjoint hFit.sepFrameStream ho
      rw [Nat.add_assoc, e.frame _ (frameOutside _ hf) (Or.inl (by omega)), ← Nat.add_assoc]
      exact h.emitted_at i k
    · simpa only [hstreamAddr] using e.new_records
  · have hb := h.stream_bound
    rw [List.flatMap_cons, entry_generator_job_step_words job, List.append_assoc,
      ← List.flatMap_append, List.length_append] at hb
    simpa only [List.length_append, Nat.add_assoc] using hb

private theorem entry_generator_frame_addr_fit {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x) :
    Fits W (x.regs frame + 5) := by
  have hl := entry_job_frame_bound h.ordered_levels h.suffix_levels
  rw [List.length_cons] at hl
  apply hFit.frameEnd.of_le
  rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel, EntryGeneratorLayout.frameWords]
  omega

private structure EntryGeneratorPrepared (layout : EntryGeneratorLayout) (job : EntryGeneratorJob)
    (row : Fin 6 → ℕ) (x p z : Data 50) : Prop where
  guard : (Cond.lt level levelEnd).Holds p
  snapshot : entryFrameRegs z = job.frameAt layout.descriptorEnd
  tag_eq : z.regs tag = row 0
  argA_eq : z.regs argA = row 1
  argB_eq : z.regs argB = row 2
  degree_eq : z.regs degree = row 3
  modulus_eq : z.regs modulus = row 4
  point_eq : z.regs point = row 5
  keep : ∀ i : Fin 50, i.val < 12 ∨ 27 ≤ i.val → z.regs i = x.regs i
  memory : z.mem = x.mem

private theorem entry_prepare_generation_step {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hrow : job.levels = row :: tail) :
    ∃ p z, ExecWithin W readEntryFrame x p 12 ∧ ExecWithin W readEntryLevel p z 12 ∧
       EntryGeneratorPrepared layout job row x p z := by
  let f := job.frameAt layout.descriptorEnd
  have hfLevel : f.level = layout.descriptorEnd - 6 * (tail.length + 1) := by
    have he : f.level = layout.descriptorEnd - 6 * job.levels.length := by cases job <;> rfl
    rw [he, hrow, List.length_cons]
  obtain ⟨front, hfront⟩ := h.suffix_levels job (List.mem_cons_self ..)
  rw [hrow] at hfront
  have hLen : layout.descriptors.length = front.length + tail.length + 1 := by
    rw [← hfront, List.length_append, List.length_cons, Nat.add_assoc]
  have hfAddr : f.level = layout.descriptorBase + 6 * front.length := by
    rw [hfLevel, EntryGeneratorLayout.descriptorEnd, hLen]
    omega
  have hfBelow : f.level + 5 < layout.descriptorEnd := by
    rw [hfAddr, EntryGeneratorLayout.descriptorEnd, hLen]
    omega
  have hxData := h.descriptors_at
  rw [← hfront] at hxData
  have hTail := (entry_records_at_split hxData).2
  obtain ⟨p, hp, hpFields, hpMem, hpRegs⟩ := read_entry_frame_exec f h.constants.1
    (entry_generator_frame_addr_fit hFit h) (entry_generator_head_frame h)
  have hpLevel : p.regs level = f.level := congrArg EntryGeneratorFrame.level hpFields
  have pKeep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) : p.regs i = x.regs i := by
    apply hpRegs i <;> intro e <;> have he := congrArg Fin.val e <;>
      norm_num [addr, level, mask, dst, phase, pending, selected] at he <;> omega
  have hTest : (Cond.lt level levelEnd).Holds p := by
    rw [Cond.holds_lt, hpLevel, pKeep _ (by decide), h.level_end_eq]
    omega
  let decoded : EntryLevel := ⟨row 0, row 1, row 2, row 3, row 4, row 5⟩
  have hdecoded : decoded.record = row := by funext i; fin_cases i <;> rfl
  have hdata (i : Fin 6) : p.mem (p.regs level + i.val) = decoded.record i := by
    rw [hpMem, hpLevel, hfAddr, hdecoded]
    exact hTail ⟨0, by simp⟩ i
  obtain ⟨z, hz, htag, ha, hb, hd, hm, hc, hmem, hregs⟩ := read_entry_level_exec decoded
    ((pKeep _ (by decide)).trans h.constants.1) (by rw [hpLevel]; exact hFit.descriptorEnd.of_le hfBelow.le) hdata
  have zKeep (i : Fin 50) (hi : i.val < 18 ∨ 27 ≤ i.val) : z.regs i = p.regs i := by
    apply hregs i <;> intro e <;> have he := congrArg Fin.val e <;>
      norm_num [addr, tag, argA, argB, degree, modulus, point] at he <;> omega
  have hzFields : entryFrameRegs z = f := by
    unfold entryFrameRegs
    rw [zKeep level (by decide), zKeep mask (by decide), zKeep dst (by decide), zKeep phase (by decide),
      zKeep pending (by decide), zKeep selected (by decide)]
    exact hpFields
  exact ⟨p, z, hp, hz, ⟨hTest, hzFields, htag, ha, hb, hd, hm, hc,
    fun i hi => (zKeep i (by omega)).trans (pKeep i hi), hmem.trans hpMem⟩⟩

open DesignPIR.Lib.Tables in
private theorem entry_generator_terminal_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (maskWord dstWord : ℕ) (hFit : layout.IsValid W)
    (h : EntryGeneratorState W layout (.descend [] maskWord dstWord :: jobs) emitted x) :
    ∃ y, ExecWithin W generateEntryStep x y 40 ∧
      EntryGeneratorEffect layout (.descend [] maskWord dstWord) jobs x y := by
  let f := (EntryGeneratorJob.descend [] maskWord dstWord).frameAt layout.descriptorEnd
  have hs : Fits W (x.regs streamNext + 8) := by
    have hb := h.stream_bound
    change 8 * (emitted.length + (entryQueryWords maskWord dstWord :: jobs.flatMap EntryGeneratorJob.words).length) ≤
      layout.streamWords at hb
    rw [h.stream_eq]
    apply hFit.streamEnd.of_le
    simp only [List.length_cons] at hb
    omega
  obtain ⟨y, hy, hyNext, hyWords, hyPop, hyFrame⟩ := generate_entry_query_step_exec f h.constants.1 h.constants.2.1
    (entry_generator_frame_addr_fit hFit h) hs (by simp only [h.level_end_eq, f, EntryGeneratorJob.frameAt, List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.le_refl])
    (entry_generator_head_frame h)
  refine ⟨y, hy, ⟨fun i hi => hy.regs_eq (generate_entry_step_preserves hi), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · cases jobs with
    | nil =>
      have hf : x.regs frame = layout.frameBase := by rw [h.frame_eq]; rfl
      rw [h.frame_base_eq, hf, ite_eq_right (Nat.lt_irrefl _)] at hyPop
      exact hyPop.1
    | cons j js =>
      have hlt : x.regs frameBase < x.regs frame := by rw [h.frame_base_eq, h.frame_eq]; simp
      rw [ite_eq_left hlt, h.frame_eq, h.constants.2.2.2.2] at hyPop
      change y.regs frame = layout.frameBase + 6 * ((j :: js).length - 1)
      rw [hyPop.1]
      simp only [List.length_cons]
      omega
  · cases jobs with
    | nil =>
      have hf : x.regs frame = layout.frameBase := by rw [h.frame_eq]; rfl
      rw [h.frame_base_eq, hf, ite_eq_right (Nat.lt_irrefl _)] at hyPop
      exact hyPop.2
    | cons j js =>
      have hlt : x.regs frameBase < x.regs frame := by rw [h.frame_base_eq, h.frame_eq]; simp
      rw [ite_eq_left hlt, h.running_eq] at hyPop
      exact hyPop.2
  · exact hyNext
  · intro i
    exact False.elim (Nat.not_lt_zero _ i.isLt)
  · intro i k
    have hi : i.val = 0 := Fin.val_eq_zero i
    have hg : (EntryGeneratorJob.descend [] maskWord dstWord).step.1.get i = entryQueryWords maskWord dstWord :=
      List.getElem_singleton i.isLt
    rw [hi, Nat.mul_zero, Nat.add_zero, hg]
    exact hyWords k
  · intro p _ hp
    exact hyFrame p hp

private theorem entry_records_at_nil {n : ℕ} (x : Data 50) (base : ℕ) :
    entryRecordsAt (n := n) x base [] := by
  intro i
  exact False.elim (Nat.not_lt_zero _ i.isLt)

private theorem entry_records_at_singleton {n : ℕ} {x : Data 50} {base : ℕ} {row : Fin n → ℕ}
    (h : ∀ k : Fin n, x.mem (base + k.val) = row k) : entryRecordsAt x base [row] := by
  intro i k
  have hi : i.val = 0 := Fin.val_eq_zero i
  rw [hi, Nat.mul_zero, Nat.add_zero]
  rw [List.get_eq_getElem, List.getElem_singleton]
  exact h k

private theorem entry_records_at_pair {n : ℕ} {x : Data 50} {base : ℕ} {a b : Fin n → ℕ}
    (ha : ∀ k : Fin n, x.mem (base + k.val) = a k)
    (hb : ∀ k : Fin n, x.mem (base + n + k.val) = b k) : entryRecordsAt x base [a, b] := by
  exact entry_records_at_append (a := [a]) (b := [b]) (entry_records_at_singleton ha)
    (by simpa only [List.length_singleton, Nat.mul_one] using entry_records_at_singleton hb)

private theorem entry_generator_new_level {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x p z}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)}
    (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hrow : job.levels = row :: tail) (prep : EntryGeneratorPrepared layout job row x p z) :
    z.regs level + 6 = layout.descriptorEnd - 6 * tail.length := by
  have hl : (job.frameAt layout.descriptorEnd).level = layout.descriptorEnd - 6 * job.levels.length := by
    cases job <;> rfl
  have he : z.regs level = layout.descriptorEnd - 6 * (tail.length + 1) := by
    change (entryFrameRegs z).level = _
    rw [prep.snapshot, hl, hrow, List.length_cons]
  have hrows := (h.suffix_levels _ (List.mem_cons_self ..)).length_le
  rw [hrow, List.length_cons] at hrows
  have hb := Nat.le_add_left (6 * layout.descriptors.length) layout.descriptorBase
  change 6 * layout.descriptors.length ≤ layout.descriptorEnd at hb
  omega

open DesignPIR.Lib.Tables in
private theorem entry_generator_step_space {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x) :
    Fits W (x.regs frame + 6 * job.step.2.length) ∧
      Fits W (x.regs streamNext + 8 * job.step.1.length) := by
  have hjobs : (job.step.2 ++ jobs).Pairwise (fun a b => a.levels.length < b.levels.length) := by
    obtain ⟨hn, hnLevels⟩ := entry_generator_job_step_levels job
    obtain ⟨ho, hsorted⟩ := List.pairwise_cons.mp h.ordered_levels
    exact List.pairwise_append.mpr ⟨hn, hsorted, fun a ha b hb => ((hnLevels a ha).1.length_le).trans_lt (ho b hb)⟩
  have hSuffix (j : EntryGeneratorJob) (hj : j ∈ job.step.2 ++ jobs) : j.levels <:+ layout.descriptors := by
    rcases List.mem_append.mp hj with hn | ht
    · exact ((entry_generator_job_step_levels job).2 j hn).1.trans (h.suffix_levels job (List.mem_cons_self ..))
    · exact h.suffix_levels j (List.mem_cons_of_mem _ ht)
  constructor
  · have hc := entry_job_frame_bound hjobs hSuffix
    rw [List.length_append] at hc
    apply hFit.frameEnd.of_le
    rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel, EntryGeneratorLayout.frameWords]
    omega
  · have hb := h.stream_bound
    rw [List.flatMap_cons, entry_generator_job_step_words job, List.append_assoc, List.length_append] at hb
    apply hFit.streamEnd.of_le
    rw [h.stream_eq]
    omega

open DesignPIR.Lib.Tables in
private theorem entry_generator_step_separated {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hRecords : job.step.1.length = 1) :
    DisjointWords (x.regs frame) 6 (x.regs streamNext) 8 := by
  have hf := entry_job_frame_bound h.ordered_levels h.suffix_levels
  rw [List.length_cons] at hf
  have hs := h.stream_bound
  rw [List.flatMap_cons, entry_generator_job_step_words job, List.append_assoc, List.length_append, hRecords] at hs
  have hd := hFit.sepFrameStream
  unfold DisjointWords at hd ⊢
  unfold EntryGeneratorLayout.frameWords at hd
  rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel, h.stream_eq]
  omega

set_option maxHeartbeats 1000000 in
open DesignPIR.Lib.Tables in
private theorem entry_generator_keep_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord : ℕ)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (.descend (row :: tail) maskWord dstWord :: jobs) emitted x)
    (hzero : row 0 = 0) :
    ∃ y, ExecWithin W generateEntryStep x y 41 ∧
      EntryGeneratorEffect layout (.descend (row :: tail) maskWord dstWord) jobs x y := by
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hpTag : (Cond.eq tag zero).Holds z := by
    rw [Cond.holds_eq, prep.tag_eq, hzero, prep.keep _ (by decide), h.constants.2.1]
  have hlev := congrArg EntryGeneratorFrame.level prep.snapshot
  change z.regs level = layout.descriptorEnd - 6 * (tail.length + 1) at hlev
  have hrows := (h.suffix_levels _ (List.mem_cons_self ..)).length_le
  change (row :: tail).length ≤ layout.descriptors.length at hrows
  rw [List.length_cons] at hrows
  have hstep : z.regs level + 6 = layout.descriptorEnd - 6 * tail.length := by
    have hb := Nat.le_add_left (6 * layout.descriptors.length) layout.descriptorBase
    change 6 * layout.descriptors.length ≤ layout.descriptorEnd at hb
    omega
  have hNext : Fits W (z.regs level + 6) := by
    rw [hstep]
    exact hFit.descriptorEnd.of_le (Nat.sub_le _ _)
  have hzFrame : z.regs frame = x.regs frame := prep.keep _ (by decide)
  obtain ⟨y, hy, hyData, hyMem, hyRegs⟩ := skip_entry_level_exec
    ((prep.keep _ (by decide)).trans h.constants.1)
    ((prep.keep _ (by decide)).trans h.constants.2.2.2.2)
    hNext (by rw [hzFrame]; exact entry_generator_frame_addr_fit hFit h)
  have he : ExecWithin W generateEntryStep x y 41 := by
    unfold generateEntryStep
    exact (hp.seq (ExecWithin.branch_pos prep.guard (hz.seq (ExecWithin.branch_pos hpTag hy)))).mono (by decide)
  have keep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) : y.regs i = x.regs i := by
    refine (hyRegs i ?_ ?_).trans (prep.keep i hi) <;>
      intro e <;> have hv := congrArg Fin.val e <;> norm_num [addr, level] at hv <;> omega
  refine ⟨y, he, ⟨fun i hi => he.regs_eq (generate_entry_step_preserves hi), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [keep _ (by decide), h.frame_eq]
    simp only [EntryGeneratorJob.step, ite_eq_left hzero, List.singleton_append, List.length_cons]
  · rw [keep _ (by decide), h.running_eq]
    simp only [EntryGeneratorJob.step, ite_eq_left hzero, List.singleton_append]
    rfl
  · rw [keep _ (by decide)]
    simp only [EntryGeneratorJob.step, ite_eq_left hzero, List.length_nil, Nat.mul_zero, Nat.add_zero]
  · simp only [EntryGeneratorJob.step, ite_eq_left hzero]
    apply entry_records_at_singleton
    intro k
    have hf : {entryFrameRegs z with level := z.regs level + 6} =
        (EntryGeneratorJob.descend tail maskWord dstWord).frameAt layout.descriptorEnd := by
      rw [prep.snapshot, hstep]
      rfl
    simpa only [hzFrame, hf] using hyData k
  · intro i
    have q := i.isLt
    simp only [EntryGeneratorJob.step, ite_eq_left hzero, List.length_nil] at q
    omega
  · intro a hp _
    simp only [EntryGeneratorJob.step, ite_eq_left hzero, List.length_singleton, Nat.mul_one] at hp
    rw [hyMem a (by rwa [hzFrame]), prep.memory]

private theorem pop_entry_frame_exec {W : ℕ} {x : Data 50}
    (hZero : x.regs zero = 0) (hFit : Fits W (x.regs frame)) :
    ∃ y, ExecWithin W popEntryFrame x y 3 ∧
      (if x.regs frameBase < x.regs frame then y.regs frame = x.regs frame - x.regs six ∧
        y.regs running = x.regs running else y.regs frame = x.regs frame ∧ y.regs running = 0) ∧
      y.mem = x.mem ∧ y.regs streamNext = x.regs streamNext := by
  unfold popEntryFrame
  by_cases hp : x.regs frameBase < x.regs frame
  · have hf := hFit.of_le (Nat.sub_le (x.regs frame) (x.regs six))
    wram_exec [hp, hf]
    wram_simp [hp]
  · wram_exec [hp, hZero]
    wram_simp [hp, hZero]

private theorem entry_generator_pop_position {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted} {x z y : Data 50}
    (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hKeep : ∀ i : Fin 50, i.val < 12 ∨ 27 ≤ i.val → z.regs i = x.regs i)
    (hPop : if z.regs frameBase < z.regs frame then y.regs frame = z.regs frame - z.regs six ∧
      y.regs running = z.regs running else y.regs frame = z.regs frame ∧ y.regs running = 0) :
    y.regs frame = layout.frameBase + 6 * (jobs.length - 1) ∧
      y.regs running = if jobs.isEmpty then 0 else 1 := by
  have hframe : z.regs frame = layout.frameBase + 6 * jobs.length := by
    rw [hKeep _ (by decide), h.frame_eq, List.length_cons, Nat.add_sub_cancel]
  rw [hKeep frameBase (by decide), h.frame_base_eq, hframe] at hPop
  cases jobs with
  | nil =>
    simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_sub, Nat.lt_irrefl, ite_false, List.isEmpty_nil, ite_true] using hPop
  | cons j js =>
    have hg : layout.frameBase < layout.frameBase + 6 * (j :: js).length := by
      rw [List.length_cons]
      omega
    rw [ite_eq_left hg, hKeep six (by decide), h.constants.2.2.2.2,
      hKeep running (by decide), h.running_eq] at hPop
    simp only [List.isEmpty_cons] at hPop ⊢
    rw [hPop.1, hPop.2, List.length_cons, Nat.add_sub_cancel]
    omega

private theorem entry_generator_prepared_dispatch {W : ℕ} {layout : EntryGeneratorLayout} {job x p z y cost}
    {row : Fin 6 → ℕ} (prep : EntryGeneratorPrepared layout job row x p z)
    (hp : ExecWithin W readEntryFrame x p 12) (hz : ExecWithin W readEntryLevel p z 12)
    (hzZero : z.regs zero = 0) (hzOne : z.regs one = 1) (hnot0 : row 0 ≠ 0)
    (hrun : ExecWithin W (if row 0 = 1 then generateEntryChild else generateEntryLower) z y cost) :
    ExecWithin W generateEntryStep x y (cost + 30) := by
  have htag0 : ¬(Cond.eq tag zero).Holds z := by rwa [Cond.holds_eq, prep.tag_eq, hzZero]
  have htag1 : (Cond.eq tag one).Holds z ↔ row 0 = 1 := by rw [Cond.holds_eq, prep.tag_eq, hzOne]
  have hrun' : ExecWithin W (.branch (.eq tag one) generateEntryChild generateEntryLower) z y (cost + 2) := by
    by_cases hr : row 0 = 1
    · rw [ite_eq_left hr] at hrun
      exact (ExecWithin.branch_pos (htag1.mpr hr) hrun).mono (by omega)
    · rw [ite_eq_right hr] at hrun
      exact ExecWithin.branch_neg (fun ht => hr (htag1.mp ht)) hrun
  exact (hp.seq (ExecWithin.branch_pos prep.guard
    (hz.seq (ExecWithin.branch_neg htag0 hrun')))).mono (by omega)

open DesignPIR.Lib.Tables in
private theorem entry_generator_done_terms_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord : ℕ) (choice : Bool)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout
      (.terms row tail maskWord dstWord 0 choice :: jobs) emitted x)
    (htag0 : row 0 ≠ 0) (htag1 : row 0 ≠ 1) :
    ∃ y, ExecWithin W generateEntryStep x y 41 ∧
      EntryGeneratorEffect layout (.terms row tail maskWord dstWord 0 choice) jobs x y := by
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hphase : z.regs phase = 2 := congrArg EntryGeneratorFrame.phase prep.snapshot
  have hpending : z.regs pending = 0 := congrArg EntryGeneratorFrame.pending prep.snapshot
  have hzero := (prep.keep zero (by decide)).trans h.constants.2.1
  have hone := (prep.keep one (by decide)).trans h.constants.1
  have htwo := (prep.keep two (by decide)).trans h.constants.2.2.1
  have hframe : Fits W (z.regs frame) := by
    rw [prep.keep _ (by decide)]
    exact (entry_generator_frame_addr_fit hFit h).of_le (Nat.le_add_right _ _)
  obtain ⟨y, hy, hyPop, hmem, hnext⟩ := pop_entry_frame_exec hzero hframe
  have h0 : ¬(Cond.eq phase zero).Holds z := by rw [Cond.holds_eq, hphase, hzero]; decide
  have h1 : ¬(Cond.eq phase one).Holds z := by rw [Cond.holds_eq, hphase, hone]; decide
  have h2 : (Cond.eq phase two).Holds z := by rw [Cond.holds_eq, hphase, htwo]
  have h3 : ¬(Cond.lt zero pending).Holds z := by rw [Cond.holds_lt, hzero, hpending]; decide
  have hl : ExecWithin W generateEntryLower z y 11 := by
    unfold generateEntryLower
    exact (ExecWithin.branch_neg h0 (ExecWithin.branch_neg h1
      (ExecWithin.branch_pos h2 (ExecWithin.branch_neg h3 hy)))).mono (by decide)
  have he := entry_generator_prepared_dispatch prep hp hz hzero hone htag0
    (by simpa only [ite_eq_right htag1] using hl)
  obtain ⟨hf, hr⟩ := entry_generator_pop_position h prep.keep hyPop
  refine ⟨y, he, ⟨fun i hi => he.regs_eq (generate_entry_step_preserves hi), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [EntryGeneratorJob.step, ite_eq_left (rfl : (0 : ℕ) = 0), ite_true, List.nil_append] using hf
  · simpa only [EntryGeneratorJob.step, ite_eq_left (rfl : (0 : ℕ) = 0), ite_true, List.nil_append] using hr
  · simpa only [EntryGeneratorJob.step, ite_eq_left (rfl : (0 : ℕ) = 0), ite_true, List.length_nil, Nat.mul_zero, Nat.add_zero] using
      hnext.trans (prep.keep streamNext (by decide))
  · simp only [EntryGeneratorJob.step, ite_true, entryJobFrames, List.reverse_nil, List.map_nil]
    exact entry_records_at_nil _ _
  · simpa only [EntryGeneratorJob.step, ite_eq_left (rfl : (0 : ℕ) = 0), ite_true] using (entry_records_at_nil (n := 8) y (x.regs streamNext))
  · intro p _ _
    rw [hmem, prep.memory]

set_option maxHeartbeats 1200000 in
open DesignPIR.Lib.Tables in
private theorem entry_generator_finish_child_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord : ℕ)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout
      (.finishChild row tail maskWord dstWord :: jobs) emitted x) :
    ∃ y, ExecWithin W generateEntryStep x y 55 ∧
      EntryGeneratorEffect layout (.finishChild row tail maskWord dstWord) jobs x y := by
  let job := EntryGeneratorJob.finishChild row tail maskWord dstWord
  have hReady : Fits W (row 3 + 4) := h.ready job (List.mem_cons_self ..)
  have htag : row 0 = 1 := h.tags job (List.mem_cons_self ..)
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hphase : z.regs phase = 1 := congrArg EntryGeneratorFrame.phase prep.snapshot
  have hdst : z.regs dst = dstWord := congrArg EntryGeneratorFrame.destination prep.snapshot
  have hzero := (prep.keep zero (by decide)).trans h.constants.2.1
  have hone := (prep.keep one (by decide)).trans h.constants.1
  have hfour := (prep.keep four (by decide)).trans h.constants.2.2.2.1
  have hcalc : Fits W (z.regs degree + z.regs four) := by rwa [prep.degree_eq, hfour]
  have hs : Fits W (x.regs streamNext + 8) := by
    exact (entry_generator_step_space hFit h).2
  have hf : Fits W (x.regs frame) :=
    (entry_generator_frame_addr_fit hFit h).of_le (Nat.le_add_right _ _)
  have hout : ∃ y, ExecWithin W generateEntryChild z y 25 ∧
      y.regs streamNext = x.regs streamNext + 8 ∧
      (∀ i : Fin 8, y.mem (x.regs streamNext + i.val) = entryChildWords row dstWord i) ∧
      y.regs frame = layout.frameBase + 6 * (jobs.length - 1) ∧ (y.regs running = if jobs.isEmpty then 0 else 1) ∧
      FrameWords x y (x.regs streamNext) 8 := by
    have hcond : ¬(Cond.eq phase zero).Holds z := by rw [Cond.holds_eq, hphase, hzero]; decide
    unfold generateEntryChild
    wram_exec [hcond, hcalc]
    apply WP.name
    intro a ha
    have hstream : a.regs streamNext = x.regs streamNext := by
      rw [ha]
      exact prep.keep _ (by decide)
    have haOne : a.regs one = 1 := by rw [ha]; exact hone
    obtain ⟨b, hb, hbNext, hbWords, hbMem, hbRegs⟩ := emit_entry_record_exec haOne (by rwa [hstream])
    apply WP.of_execWithin hb
    have hkeep (i : Fin 50) (hi : i.val < 12 ∧ i ≠ streamNext ∨ 27 ≤ i.val) :
        b.regs i = x.regs i := by
      have hs : i ≠ streamNext := by
        intro he
        subst i
        rcases hi with ⟨_, hfalse⟩ | hfalse
        · exact hfalse rfl
        · norm_num [streamNext] at hfalse
      rw [hbRegs i hs, ha]
      rw [Data.set_regs_of_ne, Data.set_regs_of_ne, Data.set_regs_of_ne, Data.set_regs_of_ne]
      · exact prep.keep i (by omega)
      all_goals
        intro e
        have hv := congrArg Fin.val e
        norm_num [tag, argA, argB, argC] at hv
        omega
    have hbFrame : b.regs frame = x.regs frame := hkeep _ (by decide)
    obtain ⟨y, hy, hyPop, hyMem, hyNext⟩ := pop_entry_frame_exec
      ((hkeep zero (by decide)).trans h.constants.2.1) (by rwa [hbFrame])
    apply WP.of_execWithin hy
    have hbWords' : ∀ i : Fin 8, b.mem (x.regs streamNext + i.val) = entryChildWords row dstWord i := by
      intro i
      rw [← hstream, hbWords]
      fin_cases i <;> rw [ha] <;>
        first | exact hone | exact hdst | exact hzero | exact prep.degree_eq | exact prep.modulus_eq |
          exact prep.point_eq | change z.regs degree + z.regs four = row 3 + 4; rw [prep.degree_eq, hfour]
    have hyP : y.regs frame = layout.frameBase + 6 * (jobs.length - 1) ∧
        y.regs running = if jobs.isEmpty then 0 else 1 := by
      -- The pop only uses registers preserved by both the record setup and emission.
      have hf : b.regs frame = layout.frameBase + 6 * jobs.length := by
        rw [hbFrame, h.frame_eq, List.length_cons, Nat.add_sub_cancel]
      rw [hkeep frameBase (by decide), h.frame_base_eq, hf] at hyPop
      cases jobs with
      | nil =>
        simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_sub, Nat.lt_irrefl, ite_false,
          List.isEmpty_nil, ite_true] using hyPop
      | cons j js =>
        have hi : layout.frameBase < layout.frameBase + 6 * (j :: js).length := by
          rw [List.length_cons]
          omega
        rw [ite_eq_left hi, hkeep six (by decide), h.constants.2.2.2.2,
          hkeep running (by decide), h.running_eq] at hyPop
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at hyPop ⊢
        rw [hyPop.1, hyPop.2, List.length_cons, Nat.add_sub_cancel]
        omega
    exact ⟨by omega, hyNext.trans (hbNext.trans (by rw [hstream])), fun i => by rw [hyMem]; exact hbWords' i,
      hyP.1, hyP.2, fun p hp => by
        rw [hyMem, hbMem p (by rwa [hstream]), ha]
        exact congrFun prep.memory p⟩
  obtain ⟨y, hy, hNext, hWords, hFrame, hRun, hMem⟩ := hout
  have he := entry_generator_prepared_dispatch prep hp hz hzero hone (by rw [htag]; decide)
    (by simpa only [ite_eq_left htag] using hy)
  refine ⟨y, he, ⟨fun i hi => he.regs_eq (generate_entry_step_preserves hi), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [EntryGeneratorJob.step, List.nil_append] using hFrame
  · exact hRun
  · simpa only [EntryGeneratorJob.step, List.length_singleton, Nat.mul_one] using hNext
  · exact entry_records_at_nil _ _
  · exact entry_records_at_singleton hWords
  · intro p _ hp
    exact hMem p hp

open DesignPIR.Lib.Tables in
private theorem entry_generator_resume_after_setup {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x a}
    {next : EntryGeneratorJob} {record : Fin 8 → ℕ}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hStep : job.step = ([record], [next]))
    (hMem : a.mem = x.mem)
    (hKeep : ∀ i : Fin 50, i.val < 12 ∨ 27 ≤ i.val → a.regs i = x.regs i)
    (hFrameData : {entryFrameRegs a with phase := 2} = next.frameAt layout.descriptorEnd)
    (hRecord : (![a.regs tag, a.regs dst, a.regs argA, a.regs argB, a.regs argC, a.regs degree,
      a.regs modulus, a.regs point] : Fin 8 → ℕ) = record) :
    ∃ y, ExecWithin W emitEntryAndResumeLower a y 29 ∧
      (∀ i : Fin 50, generatorStableRegister i → y.regs i = x.regs i) ∧
      y.regs frame = x.regs frame ∧ y.regs running = x.regs running ∧
      y.regs streamNext = x.regs streamNext + 8 ∧
      entryRecordsAt y (x.regs frame) (entryJobFrames layout [next]) ∧
      entryRecordsAt y (x.regs streamNext) [record] ∧
      EntryFrame (x.regs frame) 6 (x.regs streamNext) 8 x y := by
  have hf : a.regs frame = x.regs frame := hKeep _ (by decide)
  have hs : a.regs streamNext = x.regs streamNext := hKeep _ (by decide)
  have hSpace := (entry_generator_step_space hFit h).2
  rw [hStep, List.length_singleton, Nat.mul_one] at hSpace
  have hSep := entry_generator_step_separated hFit h (by rw [hStep]; rfl)
  obtain ⟨y, hy, hyNext, hyRecord, hyData, hyMem, hyRegs⟩ := emit_entry_and_resume_lower_exec
    ((hKeep _ (by decide)).trans h.constants.1) ((hKeep _ (by decide)).trans h.constants.2.2.1)
    (by rwa [hs]) (by rw [hf]; exact entry_generator_frame_addr_fit hFit h) (by rwa [hf, hs])
  refine ⟨y, hy, ?_, (hyRegs _ (by decide) (by decide) (by decide)).trans hf,
    (hyRegs _ (by decide) (by decide) (by decide)).trans (hKeep _ (by decide)),
    hyNext.trans (by rw [hs]), ?_, ?_, ?_⟩
  · intro i hi
    unfold generatorStableRegister at hi
    refine (hyRegs i ?_ ?_ ?_).trans (hKeep i (by omega)) <;>
      intro e <;> have hv := congrArg Fin.val e <;> norm_num [streamNext, phase, addr] at hv <;> omega
  · apply entry_records_at_singleton
    intro k
    rw [← hf, hyData, hFrameData]
  · apply entry_records_at_singleton
    intro k
    rw [← hs, hyRecord, hRecord]
  · intro a hp hq
    rw [hyMem a (by rwa [hf]) (by rwa [hs]), hMem]

private theorem entry_generator_resume_effect {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x y}
    {next : EntryGeneratorJob} {record : Fin 8 → ℕ}
    (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hStep : job.step = ([record], [next]))
    (hFixed : ∀ i : Fin 50, generatorStableRegister i → y.regs i = x.regs i)
    (hf : y.regs frame = x.regs frame) (hr : y.regs running = x.regs running)
    (hs : y.regs streamNext = x.regs streamNext + 8)
    (hFrames : entryRecordsAt y (x.regs frame) (entryJobFrames layout [next]))
    (hRecords : entryRecordsAt y (x.regs streamNext) [record])
    (hMem : EntryFrame (x.regs frame) 6 (x.regs streamNext) 8 x y) :
    EntryGeneratorEffect layout job jobs x y := by
  refine ⟨hFixed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hf, h.frame_eq, hStep, List.singleton_append, List.length_cons]
  · rw [hr, h.running_eq, hStep, List.singleton_append]
    rfl
  · rwa [hStep, List.length_singleton, Nat.mul_one]
  · rwa [hStep]
  · rwa [hStep]
  · rwa [hStep, List.length_singleton, List.length_singleton, Nat.mul_one, Nat.mul_one]

set_option maxHeartbeats 1200000 in
private theorem entry_generator_finish_base_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord : ℕ)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (.finishBase row tail maskWord dstWord :: jobs) emitted x) :
    ∃ y, ExecWithin W generateEntryStep x y 70 ∧
      EntryGeneratorEffect layout (.finishBase row tail maskWord dstWord) jobs x y := by
  let job := EntryGeneratorJob.finishBase row tail maskWord dstWord
  have ⟨htag0, htag1⟩ : job.tagCorrect := h.tags job (List.mem_cons_self ..)
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hphase : z.regs phase = 1 := congrArg EntryGeneratorFrame.phase prep.snapshot
  have hdst : z.regs dst = dstWord := congrArg EntryGeneratorFrame.destination prep.snapshot
  have hzero := (prep.keep zero (by decide)).trans h.constants.2.1
  have hone := (prep.keep one (by decide)).trans h.constants.1
  have h3 : Fits W 3 := by
    exact (hFit.slots.of_le (by
      have hm := (h.suffix_levels job (List.mem_cons_self ..)).length_le
      change (row :: tail).length ≤ layout.descriptors.length at hm
      rw [List.length_cons] at hm
      omega))
  have hlocal : ∃ y, ExecWithin W generateEntryLower z y 40 ∧ EntryGeneratorEffect layout job jobs x y := by
    have hg0 : ¬(Cond.eq phase zero).Holds z := by rw [Cond.holds_eq, hphase, hzero]; decide
    have hg1 : (Cond.eq phase one).Holds z := by rw [Cond.holds_eq, hphase, hone]
    unfold generateEntryLower
    wram_exec [hg0, hg1, h3]
    apply WP.name
    intro a ha
    have haKeep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) : a.regs i = x.regs i := by
      rw [ha]
      repeat' rw [Data.set_regs_of_ne]
      · exact prep.keep i hi
      all_goals
        intro e
        have hv := congrArg Fin.val e
        norm_num [tag, argA, argB, argC, degree, modulus, point] at hv
        omega
    have haFrame : entryFrameRegs a = job.frameAt layout.descriptorEnd := by
      rw [ha]
      exact prep.snapshot
    let next := EntryGeneratorJob.terms row tail maskWord dstWord (row 1) false
    have he : job.step = ([entryClearWords dstWord], [next]) := rfl
    obtain ⟨y, hy, hfixed, hf, hr, hs, hm, hrec, hfmem⟩ :=
      entry_generator_resume_after_setup hFit h he (by rw [ha]; exact prep.memory) haKeep
        (by rw [haFrame]; rfl)
        (by funext i; fin_cases i <;> rw [ha] <;> first | rfl | exact hzero | exact hdst)
    apply WP.of_execWithin hy
    exact ⟨by omega, entry_generator_resume_effect h he hfixed hf hr hs hm hrec hfmem⟩
  obtain ⟨y, hy, hyEffect⟩ := hlocal
  exact ⟨y, entry_generator_prepared_dispatch prep hp hz hzero hone htag0
    (by simpa only [ite_eq_right htag1] using hy), hyEffect⟩

set_option maxHeartbeats 1200000 in
private theorem entry_generator_finish_term_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord pendingWord : ℕ) (choice : Bool)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout
      (.finishTerm row tail maskWord dstWord pendingWord choice :: jobs) emitted x) :
    ∃ y, ExecWithin W generateEntryStep x y 70 ∧
      EntryGeneratorEffect layout (.finishTerm row tail maskWord dstWord pendingWord choice) jobs x y := by
  let job := EntryGeneratorJob.finishTerm row tail maskWord dstWord pendingWord choice
  have ⟨htag0, htag1⟩ : job.tagCorrect := h.tags job (List.mem_cons_self ..)
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hphase : z.regs phase = 3 := congrArg EntryGeneratorFrame.phase prep.snapshot
  have hdst : z.regs dst = dstWord := congrArg EntryGeneratorFrame.destination prep.snapshot
  have hc : z.regs selected = choice.toNat := congrArg EntryGeneratorFrame.selected prep.snapshot
  have hzero := (prep.keep zero (by decide)).trans h.constants.2.1
  have hone := (prep.keep one (by decide)).trans h.constants.1
  have htwo := (prep.keep two (by decide)).trans h.constants.2.2.1
  have hslot := h.dst_bound job (List.mem_cons_self ..)
  change dstWord ≤ 2 * (layout.descriptors.length - (row :: tail).length) at hslot
  have hdst2 : Fits W (z.regs dst + z.regs two) := by
    rw [hdst, htwo]
    exact hFit.slots.of_le (by omega)
  have hdst1 : Fits W (z.regs dst + z.regs one) := by
    rw [hdst, hone]
    exact hFit.slots.of_le (by omega)
  have hlocal : ∃ y, ExecWithin W generateEntryLower z y 40 ∧ EntryGeneratorEffect layout job jobs x y := by
    have hg0 : ¬(Cond.eq phase zero).Holds z := by rw [Cond.holds_eq, hphase, hzero]; decide
    have hg1 : ¬(Cond.eq phase one).Holds z := by rw [Cond.holds_eq, hphase, hone]; decide
    have hg2 : ¬(Cond.eq phase two).Holds z := by rw [Cond.holds_eq, hphase, htwo]; decide
    unfold generateEntryLower
    wram_exec [hg0, hg1, hg2, hdst1, hdst2]
    apply WP.name
    intro a ha
    have haKeep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) : a.regs i = x.regs i := by
      rw [ha]
      repeat' rw [Data.set_regs_of_ne]
      · exact prep.keep i hi
      all_goals
        intro e
        have hv := congrArg Fin.val e
        norm_num [tag, argA, argB, argC] at hv
        omega
    have haFrame : entryFrameRegs a = job.frameAt layout.descriptorEnd := by
      rw [ha]
      exact prep.snapshot
    let next := EntryGeneratorJob.terms row tail maskWord dstWord pendingWord choice
    have he : job.step = ([entryHornerWords row dstWord choice], [next]) := rfl
    obtain ⟨y, hy, hfixed, hf, hr, hs, hm, hrec, hfmem⟩ :=
      entry_generator_resume_after_setup hFit h he (by rw [ha]; exact prep.memory) haKeep
        (by rw [haFrame]; rfl)
        (by
          funext i
          fin_cases i <;> rw [ha] <;>
            first | exact htwo | exact hdst | exact hc | exact prep.degree_eq | exact prep.modulus_eq |
              exact prep.point_eq | change z.regs dst + z.regs two = dstWord + 2; rw [hdst, htwo] |
              change z.regs dst + z.regs one = dstWord + 1; rw [hdst, hone])
    apply WP.of_execWithin hy
    exact ⟨by omega, entry_generator_resume_effect h he hfixed hf hr hs hm hrec hfmem⟩
  obtain ⟨y, hy, hyEffect⟩ := hlocal
  exact ⟨y, entry_generator_prepared_dispatch prep hp hz hzero hone htag0
    (by simpa only [ite_eq_right htag1] using hy), hyEffect⟩

open DesignPIR.Lib.Tables in
private theorem entry_generator_push_after_setup {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x a}
    {child parent : EntryGeneratorJob}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hstep : job.step = ([], [child, parent]))
    (hNext : Fits W (a.regs level + 6))
    (hMem : FrameWords x a (x.regs frame) 6)
    (hKeep : ∀ i : Fin 50, (i.val < 12 ∨ 27 ≤ i.val) ∧ i.val ≤ 35 → a.regs i = x.regs i)
    (hParent : ∀ i : Fin 6, a.mem (x.regs frame + i.val) = (parent.frameAt layout.descriptorEnd).words i)
    (hChild : EntryGeneratorFrame.mk (a.regs level + 6) (a.regs mask) (a.regs dst) 0 0 0 =
      child.frameAt layout.descriptorEnd) :
    ∃ y, ExecWithin W pushEntryFrame a y 17 ∧
      y.regs frame = x.regs frame + 6 ∧ y.regs running = x.regs running ∧
      y.regs streamNext = x.regs streamNext ∧
      entryRecordsAt y (x.regs frame) (entryJobFrames layout [child, parent]) ∧
      FrameWords x y (x.regs frame) 12 := by
  have hf : a.regs frame = x.regs frame := hKeep _ (by decide)
  have hSpace := (entry_generator_step_space hFit h).1
  rw [hstep] at hSpace
  have hSpace' : Fits W (a.regs frame + 6 + 5) := by
    change Fits W (x.regs frame + 12) at hSpace
    rw [hf]
    exact hSpace.of_le (by omega)
  obtain ⟨y, hy, hyFp, hyFrame, hyMem, hyRegs⟩ := push_entry_frame_exec
    ((hKeep _ (by decide)).trans h.constants.1) ((hKeep _ (by decide)).trans h.constants.2.2.2.2)
    ((hKeep _ (by decide)).trans h.constants.2.1) hNext hSpace'
  have keep (i : Fin 50) (hi : i = running ∨ i = streamNext) : y.regs i = x.regs i := by
    rcases hi with rfl | rfl
    · exact (hyRegs running (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hKeep running (by decide))
    · exact (hyRegs streamNext (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (hKeep streamNext (by decide))
  refine ⟨y, hy, hyFp.trans (by rw [hf]), keep _ (Or.inl rfl), keep _ (Or.inr rfl), ?_, ?_⟩
  · apply entry_records_at_pair
    · intro i
      have ho : OutsideWords (a.regs frame + 6) 6 (x.regs frame + i.val) := by
        unfold OutsideWords
        rw [hf]
        exact Or.inl (Nat.add_lt_add_left i.isLt _)
      rw [hyMem _ ho]
      exact hParent i
    · intro i
      have hi := hyFrame i
      rwa [hf, hChild] at hi
  · intro p hp
    have hl : OutsideWords (x.regs frame) 6 p := by
      unfold OutsideWords at hp ⊢
      omega
    have hr : OutsideWords (a.regs frame + 6) 6 p := by
      unfold OutsideWords at hp ⊢
      rw [hf]
      omega
    rw [hyMem p hr, hMem p hl]

open DesignPIR.Lib.Tables in
private theorem entry_generator_push_effect {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x y}
    {child parent : EntryGeneratorJob}
    (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hstep : job.step = ([], [child, parent]))
    (hFixed : ∀ i : Fin 50, generatorStableRegister i → y.regs i = x.regs i)
    (hf : y.regs frame = x.regs frame + 6) (hr : y.regs running = x.regs running)
    (hs : y.regs streamNext = x.regs streamNext)
    (hFrames : entryRecordsAt y (x.regs frame) (entryJobFrames layout [child, parent]))
    (hMem : FrameWords x y (x.regs frame) 12) :
    EntryGeneratorEffect layout job jobs x y := by
  refine ⟨hFixed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf, h.frame_eq, hstep, List.length_cons, Nat.add_sub_cancel]
    simp only [List.cons_append, List.nil_append, List.length_cons, Nat.add_sub_cancel]
    omega
  · rw [hr, h.running_eq, hstep]
    rfl
  · simpa only [hstep, List.length_nil, Nat.mul_zero, Nat.add_zero] using hs
  · rwa [hstep]
  · simpa only [hstep] using (entry_records_at_nil (n := 8) y (x.regs streamNext))
  · rw [hstep]
    intro p hf _
    exact hMem p hf

open DesignPIR.Lib.Tables in
private theorem entry_generator_write_parent_frame {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x a}
    (parent : EntryGeneratorJob) (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hKeep : ∀ i : Fin 50, (i.val < 12 ∨ 27 ≤ i.val) ∧ i.val ≤ 35 → a.regs i = x.regs i)
    (hMem : a.mem = x.mem) (hParent : entryFrameRegs a = parent.frameAt layout.descriptorEnd) :
    ∃ b, ExecWithin W writeEntryFrame a b 12 ∧
      (∀ i : Fin 6, b.mem (x.regs frame + i.val) = (parent.frameAt layout.descriptorEnd).words i) ∧
      FrameWords x b (x.regs frame) 6 ∧
      (∀ i : Fin 50, i ≠ addr → b.regs i = a.regs i) := by
  have hf : a.regs frame = x.regs frame := hKeep _ (by decide)
  obtain ⟨b, hb, hbFrame, hbMem, hbRegs⟩ := write_entry_frame_exec
    ((hKeep _ (by decide)).trans h.constants.1) (by rw [hf]; exact entry_generator_frame_addr_fit hFit h)
  rw [hf, hParent] at hbFrame
  exact ⟨b, hb, hbFrame, fun p hp => by rw [hbMem p (by rwa [hf]), hMem], hbRegs⟩

set_option maxHeartbeats 1200000 in
private theorem entry_generator_begin_lower_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord : ℕ)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (.descend (row :: tail) maskWord dstWord :: jobs) emitted x)
    (htag0 : row 0 ≠ 0) (htag1 : row 0 ≠ 1) :
    ∃ y, ExecWithin W generateEntryStep x y 64 ∧
      EntryGeneratorEffect layout (.descend (row :: tail) maskWord dstWord) jobs x y := by
  let job := EntryGeneratorJob.descend (row :: tail) maskWord dstWord
  let parent := EntryGeneratorJob.finishBase row tail maskWord dstWord
  let child := EntryGeneratorJob.descend tail maskWord (dstWord + 1)
  have hstep : job.step = ([], [child, parent]) := by
    simp only [job, parent, child, EntryGeneratorJob.step, ite_eq_right htag0, ite_eq_right htag1]
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hphase : z.regs phase = 0 := congrArg EntryGeneratorFrame.phase prep.snapshot
  have hmask : z.regs mask = maskWord := congrArg EntryGeneratorFrame.mask prep.snapshot
  have hdst : z.regs dst = dstWord := congrArg EntryGeneratorFrame.destination prep.snapshot
  have hzero := (prep.keep zero (by decide)).trans h.constants.2.1
  have hone := (prep.keep one (by decide)).trans h.constants.1
  have hNext := entry_generator_new_level h (row := row) (tail := tail) rfl prep
  have hslot := h.dst_bound job (List.mem_cons_self ..)
  change dstWord ≤ 2 * (layout.descriptors.length - (row :: tail).length) at hslot
  have hdstFit : Fits W (dstWord + 1) := hFit.slots.of_le (by omega)
  have hlocal : ∃ y, ExecWithin W generateEntryLower z y 34 ∧
      y.regs frame = x.regs frame + 6 ∧ y.regs running = x.regs running ∧
      y.regs streamNext = x.regs streamNext ∧
      entryRecordsAt y (x.regs frame) (entryJobFrames layout [child, parent]) ∧
      DesignPIR.Lib.Tables.FrameWords x y (x.regs frame) 12 := by
    have hg : (Cond.eq phase zero).Holds z := by rw [Cond.holds_eq, hphase, hzero]
    unfold generateEntryLower
    wram_exec [hg]
    apply WP.name
    intro a ha
    have haKeep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) : a.regs i = x.regs i := by
      rw [ha]
      repeat' rw [Data.set_regs_of_ne]
      · exact prep.keep i hi
      all_goals
        intro e
        have hv := congrArg Fin.val e
        norm_num [pending, phase] at hv
        omega
    have haFrame : entryFrameRegs a = parent.frameAt layout.descriptorEnd := by
      have hl : z.regs level = layout.descriptorEnd - 6 * (tail.length + 1) :=
        congrArg EntryGeneratorFrame.level prep.snapshot
      have hsel : z.regs selected = 0 := congrArg EntryGeneratorFrame.selected prep.snapshot
      rw [ha]
      change EntryGeneratorFrame.mk (z.regs level) (z.regs mask) (z.regs dst) (z.regs one)
        (z.regs argA) (z.regs selected) = _
      rw [hl, hmask, hdst, hone, prep.argA_eq, hsel]
      rfl
    obtain ⟨b, hb, hbFrame, hbMem, hbRegs⟩ := entry_generator_write_parent_frame parent hFit h (fun i hi => haKeep i hi.1)
      (by rw [ha]; exact prep.memory) haFrame
    apply WP.of_execWithin hb
    have hbOne : b.regs one = 1 := (hbRegs one (by decide)).trans (by rw [ha]; exact hone)
    have hbDst : b.regs dst = dstWord := (hbRegs dst (by decide)).trans (by rw [ha]; exact hdst)
    have hbMask : b.regs mask = maskWord := (hbRegs mask (by decide)).trans (by rw [ha]; exact hmask)
    have hbNext : b.regs level + 6 = layout.descriptorEnd - 6 * tail.length := by
      rw [hbRegs level (by decide), ha]
      exact hNext
    wram_exec [hbOne, hbDst, hdstFit]
    apply WP.name
    intro c hc
    have hcKeep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) : c.regs i = x.regs i := by
      rw [hc, Data.set_regs_of_ne, hbRegs]
      · exact haKeep i hi
      all_goals
        intro e
        have hv := congrArg Fin.val e
        norm_num [addr, dst] at hv
        omega
    obtain ⟨y, hy, hyFp, hyRun, hyStream, hyFrames, hyMem⟩ := entry_generator_push_after_setup hFit h hstep
      (by rw [hc]; change Fits W (b.regs level + 6); rw [hbNext]
          exact hFit.descriptorEnd.of_le (Nat.sub_le _ _))
      (fun p hp => by rw [hc]; exact hbMem p hp) (fun i hi => hcKeep i hi.1)
      (fun i => by rw [hc]; exact hbFrame i)
      (by rw [hc]; change EntryGeneratorFrame.mk (b.regs level + 6) (b.regs mask) (dstWord + 1) 0 0 0 = _
          rw [hbNext, hbMask]; rfl)
    apply WP.of_execWithin hy
    exact ⟨by omega, hyFp, hyRun, hyStream, hyFrames, hyMem⟩
  obtain ⟨y, hy, hyFp, hyRun, hyStream, hyFrames, hyMem⟩ := hlocal
  have he := entry_generator_prepared_dispatch prep hp hz hzero hone htag0
    (by simpa only [ite_eq_right htag1] using hy)
  exact ⟨y, he, entry_generator_push_effect h hstep (fun i hi => he.regs_eq (generate_entry_step_preserves hi))
    hyFp hyRun hyStream hyFrames hyMem⟩

private theorem entry_generator_rotate_bank_injective : entryGeneratorRotateBank.Injective := by decide

private theorem entry_generator_rotate_keep {W : ℕ} {a b : Data 50}
    (h : ExecWithin W (rotateMaskCode.rename entryGeneratorRotateBank) a b 7)
    (i : Fin 50) (hi : i.val < 43) : b.regs i = a.regs i := by
  apply h.regs_eq
  apply Code.preserves_rename_of_forall_ne
  intro j e
  have he := congrArg Fin.val e
  fin_cases j <;> norm_num [entryGeneratorRotateBank] at he <;> omega

set_option maxHeartbeats 1200000 in
open DesignPIR.Lib.Tables in
private theorem entry_generator_begin_child_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord : ℕ)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (.descend (row :: tail) maskWord dstWord :: jobs) emitted x)
    (htag : row 0 = 1) :
    ∃ y, ExecWithin W generateEntryStep x y 73 ∧
      EntryGeneratorEffect layout (.descend (row :: tail) maskWord dstWord) jobs x y := by
  let job := EntryGeneratorJob.descend (row :: tail) maskWord dstWord
  let parent := EntryGeneratorJob.finishChild row tail maskWord dstWord
  let child := EntryGeneratorJob.descend tail (rotateMask (row 1) maskWord (row 2)) dstWord
  have htag0 : row 0 ≠ 0 := by rw [htag]; decide
  have hstep : job.step = ([], [child, parent]) := by
    simp only [job, parent, child, EntryGeneratorJob.step, ite_eq_right htag0, ite_eq_left htag]
  have hReady := h.ready job (List.mem_cons_self ..)
  change (if row 0 = 0 then entryGeneratorReady W layout.top tail maskWord else if row 0 = 1 then _ else _) at hReady
  rw [ite_eq_right htag0, ite_eq_left htag] at hReady
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hphase : z.regs phase = 0 := congrArg EntryGeneratorFrame.phase prep.snapshot
  have hmask : z.regs mask = maskWord := congrArg EntryGeneratorFrame.mask prep.snapshot
  have hdst : z.regs dst = dstWord := congrArg EntryGeneratorFrame.destination prep.snapshot
  have hzero := (prep.keep zero (by decide)).trans h.constants.2.1
  have hone := (prep.keep one (by decide)).trans h.constants.1
  have hNext := entry_generator_new_level h (row := row) (tail := tail) rfl prep
  have hlocal : ∃ y, ExecWithin W generateEntryChild z y 43 ∧
      y.regs frame = x.regs frame + 6 ∧ y.regs running = x.regs running ∧
      y.regs streamNext = x.regs streamNext ∧ entryRecordsAt y (x.regs frame) (entryJobFrames layout [child, parent]) ∧
      FrameWords x y (x.regs frame) 12 := by
    have hg : (Cond.eq phase zero).Holds z := by rw [Cond.holds_eq, hphase, hzero]
    unfold generateEntryChild
    wram_exec [hg]
    apply WP.name
    intro a ha
    have haKeep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) : a.regs i = x.regs i := by
      rw [ha, Data.set_regs_of_ne]
      · exact prep.keep i hi
      · intro e
        have hv := congrArg Fin.val e
        norm_num [phase] at hv
        omega
    have haFrame : entryFrameRegs a = parent.frameAt layout.descriptorEnd := by
      rw [ha]
      change {entryFrameRegs z with phase := z.regs one} = _
      rw [prep.snapshot, hone]
      rfl
    obtain ⟨b, hb, hbFrame, hbMem, hbRegs⟩ := entry_generator_write_parent_frame parent hFit h (fun i hi => haKeep i hi.1)
      (by rw [ha]; exact prep.memory) haFrame
    apply WP.of_execWithin hb
    wram_exec
    apply WP.name
    intro c hc
    have hcArgA : (c.comap entryGeneratorRotateBank).regs 1 = row 1 := by
      change c.regs (entryGeneratorRotateBank 1) = row 1
      rw [hc]
      exact (hbRegs argA (by decide)).trans (by rw [ha]; exact prep.argA_eq)
    have hcMask : (c.comap entryGeneratorRotateBank).regs 2 = maskWord := by
      change c.regs (entryGeneratorRotateBank 2) = maskWord
      rw [hc]
      exact (hbRegs mask (by decide)).trans (by rw [ha]; exact hmask)
    have hcArgB : (c.comap entryGeneratorRotateBank).regs 3 = row 2 := by
      change c.regs (entryGeneratorRotateBank 3) = row 2
      rw [hc]
      exact (hbRegs argB (by decide)).trans (by rw [ha]; exact prep.argB_eq)
    have hr := rotateMaskCode_exec (c.comap entryGeneratorRotateBank)
      (by rw [hcArgA]; exact hReady.1) (by rw [hcMask, hcArgA]; exact hReady.2.1)
      (by rw [hcArgB, hcArgA]; exact hReady.2.2.1)
    obtain ⟨d, hdExact, ⟨hdMask, _, _, _, hdMem⟩, _⟩ := Exec.rename_post entry_generator_rotate_bank_injective hr
    have hd := hdExact.within
    change d.regs (entryGeneratorRotateBank 0) =
      rotateMask ((c.comap entryGeneratorRotateBank).regs 1) ((c.comap entryGeneratorRotateBank).regs 2)
        ((c.comap entryGeneratorRotateBank).regs 3) at hdMask
    rw [hcArgA, hcMask, hcArgB] at hdMask
    have hdBelow (i : Fin 50) (hi : i.val < 43) : d.regs i = b.regs i := by
      have hne (j : Fin 7) : i ≠ entryGeneratorRotateBank j := by
        intro q
        have hv := congrArg Fin.val q
        fin_cases j <;> norm_num [entryGeneratorRotateBank] at hv <;> omega
      rw [entry_generator_rotate_keep hd i hi, hc, Data.set_regs_of_ne (hne 3),
        Data.set_regs_of_ne (hne 2), Data.set_regs_of_ne (hne 1)]
    apply WP.of_execWithin hd
    wram_exec [hdMask]
    apply WP.name
    intro e he
    have heKeep (i : Fin 50) (hi : i.val < 12 ∨ 27 ≤ i.val) (hLow : i.val < 43) : e.regs i = x.regs i := by
      rw [he, Data.set_regs_of_ne, hdBelow i hLow, hbRegs]
      · exact haKeep i hi
      all_goals
        intro q
        have hv := congrArg Fin.val q
        norm_num [addr, mask] at hv
        omega
    have heMem : e.mem = b.mem := by rw [he]; exact hdMem.trans (by rw [hc]; rfl)
    have heNext : e.regs level + 6 = layout.descriptorEnd - 6 * tail.length := by
      rw [he]
      change d.regs level + 6 = _
      rw [hdBelow level (by decide), hbRegs level (by decide), ha]
      exact hNext
    obtain ⟨y, hy, hyFp, hyRun, hyStream, hyFrames, hyMem⟩ := entry_generator_push_after_setup hFit h hstep
      (by rw [heNext]; exact hFit.descriptorEnd.of_le (Nat.sub_le _ _))
      (fun p hp => by rw [heMem]; exact hbMem p hp)
      (fun i hi => heKeep i hi.1 (by omega))
      (fun i => by rw [heMem]; exact hbFrame i)
      (by
        have heMask : e.regs mask = rotateMask (row 1) maskWord (row 2) := by rw [he]; rfl
        have heDst : e.regs dst = dstWord := by
          rw [he]
          change d.regs dst = dstWord
          rw [hdBelow dst (by decide), hbRegs dst (by decide), ha]
          exact hdst
        rw [heNext, heMask, heDst]; rfl)
    apply WP.of_execWithin hy
    exact ⟨by omega, hyFp, hyRun, hyStream, hyFrames, hyMem⟩
  obtain ⟨y, hy, hyFp, hyRun, hyStream, hyFrames, hyMem⟩ := hlocal
  have he := entry_generator_prepared_dispatch prep hp hz hzero hone htag0
    (by simpa only [ite_eq_left htag] using hy)
  exact ⟨y, he, entry_generator_push_effect h hstep (fun i hi => he.regs_eq (generate_entry_step_preserves hi))
    hyFp hyRun hyStream hyFrames hyMem⟩

private theorem entry_highest_bit_preserves {i : Fin 50} (hwidth : i ≠ width) (harg : i ≠ argC)
    (haux : i ≠ aux) (htmp : i ≠ tmp) : entryHighestBit.Preserves i := by
  unfold entryHighestBit entryBitSearchStep
  simp only [Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq]
  repeat' first | constructor |
    exact Ne.symm hwidth | exact Ne.symm harg | exact Ne.symm haux | exact Ne.symm htmp

private theorem selected_entry_bit (a i : ℕ) :
    (a &&& (1 <<< i)) / (1 <<< i) = (a.testBit i).toNat := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_div_two_pow, Nat.div_self (Nat.two_pow_pos _), Nat.and_one_is_mod]
  have ht : (a / 2 ^ i).testBit 0 = a.testBit i := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  cases e : a.testBit i with
  | false => exact Nat.mod_two_eq_zero_iff_testBit_zero.mpr (ht.trans e)
  | true => exact Nat.mod_two_eq_one_iff_testBit_zero.mpr (ht.trans e)

set_option maxHeartbeats 1500000 in
open DesignPIR.Lib.Tables in
private theorem entry_generator_begin_term_effect {W : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x}
    (row : Fin 6 → ℕ) (tail : List (Fin 6 → ℕ)) (maskWord dstWord pendingWord : ℕ) (choice : Bool)
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (.terms row tail maskWord dstWord pendingWord choice :: jobs) emitted x)
    (hn : pendingWord ≠ 0) :
    ∃ y, ExecWithin W generateEntryStep x y (8 * (layout.top + 1) + 80) ∧
      EntryGeneratorEffect layout (.terms row tail maskWord dstWord pendingWord choice) jobs x y := by
  let job := EntryGeneratorJob.terms row tail maskWord dstWord pendingWord choice
  let bit := 1 <<< pendingWord.log2
  let chosen := (row 2).testBit pendingWord.log2
  let parent := EntryGeneratorJob.finishTerm row tail maskWord dstWord (pendingWord % 2 ^ pendingWord.log2) chosen
  let child := EntryGeneratorJob.descend tail (maskWord ||| bit) (dstWord + 2)
  have hstep : job.step = ([], [child, parent]) := by simp only [job, EntryGeneratorJob.step, ite_eq_right hn]; rfl
  have ⟨htag0, htag1⟩ : job.tagCorrect := h.tags job (List.mem_cons_self ..)
  have hReady := h.ready job (List.mem_cons_self ..)
  have hPending : pendingWord < 2 ^ (lagrangeWidth layout.top) := hReady.1
  have hMaskFit : Fits W maskWord := hReady.2.1
  have hPendingFit : Fits W pendingWord := hPending.trans_le (Nat.pow_le_pow_right two_pos hFit.width.le)
  have hBitLe : bit ≤ pendingWord := by
    simp only [bit, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.log2_self_le hn
  have hBitFit := hPendingFit.of_le hBitLe
  have hBitPos : 0 < bit := by simp only [bit, Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
  have hxor : pendingWord ^^^ bit = pendingWord % 2 ^ pendingWord.log2 := by
    simp only [bit, Nat.shiftLeft_eq, Nat.one_mul]
    exact xor_highest_eq_mod _ hn
  have hpos : 0 < pendingWord := Nat.pos_of_ne_zero hn
  obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h rfl
  have hphase : z.regs phase = 2 := congrArg EntryGeneratorFrame.phase prep.snapshot
  have hmask : z.regs mask = maskWord := congrArg EntryGeneratorFrame.mask prep.snapshot
  have hdst : z.regs dst = dstWord := congrArg EntryGeneratorFrame.destination prep.snapshot
  have hpending : z.regs pending = pendingWord := congrArg EntryGeneratorFrame.pending prep.snapshot
  have hzero := (prep.keep zero (by decide)).trans h.constants.2.1
  have hone := (prep.keep one (by decide)).trans h.constants.1
  have htwo := (prep.keep two (by decide)).trans h.constants.2.2.1
  have htop := (prep.keep top (by decide)).trans h.top_eq
  have hNext := entry_generator_new_level h (row := row) (tail := tail) rfl prep
  have hslot := h.dst_bound job (List.mem_cons_self ..)
  change dstWord ≤ 2 * (layout.descriptors.length - (row :: tail).length) at hslot
  have hdstFit : Fits W (dstWord + 2) := hFit.slots.of_le (by omega)
  have h3 : Fits W 3 := hFit.slots.of_le (by
    have hm := (h.suffix_levels job (List.mem_cons_self ..)).length_le
    change (row :: tail).length ≤ layout.descriptors.length at hm
    rw [List.length_cons] at hm
    omega)
  have hlocal : ∃ y, ExecWithin W generateEntryLower z y (8 * (layout.top + 1) + 50) ∧
      y.regs frame = x.regs frame + 6 ∧ y.regs running = x.regs running ∧
      y.regs streamNext = x.regs streamNext ∧ entryRecordsAt y (x.regs frame) (entryJobFrames layout [child, parent]) ∧
      FrameWords x y (x.regs frame) 12 := by
    have hg0 : ¬(Cond.eq phase zero).Holds z := by rw [Cond.holds_eq, hphase, hzero]; decide
    have hg1 : ¬(Cond.eq phase one).Holds z := by rw [Cond.holds_eq, hphase, hone]; decide
    have hg2 : (Cond.eq phase two).Holds z := by rw [Cond.holds_eq, hphase, htwo]
    have hg3 : (Cond.lt zero pending).Holds z := by rw [Cond.holds_lt, hzero, hpending]; exact hpos
    unfold generateEntryLower generateEntryTerm
    wram_exec [hg0, hg1, hg2, hg3]
    obtain ⟨a, ha, haBit, haMem⟩ := entry_highest_bit_exec htop hpending hone htwo hzero hFit.stageWidth hpos
      hPendingFit (hPending.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)))
    have haOther (i : Fin 50) (hi : i ≠ width) (hc : i ≠ argC) (hau : i ≠ aux) (ht : i ≠ tmp) :
        a.regs i = z.regs i := ha.regs_eq (entry_highest_bit_preserves hi hc hau ht)
    have haPending := (haOther pending (by decide) (by decide) (by decide) (by decide)).trans hpending
    have haArgB := (haOther argB (by decide) (by decide) (by decide) (by decide)).trans prep.argB_eq
    have haAndFit : Fits W (a.regs argB &&& a.regs argC) := by
      rw [haArgB, haBit]
      exact Nat.and_lt_two_pow _ hBitFit
    have haDivFit : Fits W ((a.regs argB &&& a.regs argC) / a.regs argC) :=
      haAndFit.of_le (Nat.div_le_self _ _)
    have haXorFit : Fits W (a.regs pending ^^^ a.regs argC) := by
      rw [haPending, haBit]
      exact Nat.xor_lt_two_pow hPendingFit hBitFit
    apply WP.of_execWithin ha
    wram_exec [haAndFit, haDivFit, haXorFit, h3]
    apply WP.name
    intro b hb
    have hbKeep (i : Fin 50) (hi : (i.val < 12 ∨ 27 ≤ i.val) ∧ i.val ≤ 35) : b.regs i = x.regs i := by
      rw [hb]
      repeat' rw [Data.set_regs_of_ne]
      · rw [haOther]
        · exact prep.keep i hi.1
        all_goals
          intro e
          have hv := congrArg Fin.val e
          norm_num [width, argC, aux, tmp] at hv
          omega
      all_goals
        intro e
        have hv := congrArg Fin.val e
        norm_num [pending, phase, selected] at hv
        omega
    have hbFrame : entryFrameRegs b = parent.frameAt layout.descriptorEnd := by
      have hLevel : z.regs level = layout.descriptorEnd - 6 * (tail.length + 1) :=
        congrArg EntryGeneratorFrame.level prep.snapshot
      rw [hb]
      change EntryGeneratorFrame.mk (a.regs level) (a.regs mask) (a.regs dst) 3
        (a.regs pending ^^^ a.regs argC) ((a.regs argB &&& a.regs argC) / a.regs argC) = _
      rw [haOther level (by decide) (by decide) (by decide) (by decide),
        haOther mask (by decide) (by decide) (by decide) (by decide),
        haOther dst (by decide) (by decide) (by decide) (by decide), hmask, hdst, haPending, haArgB, haBit,
        selected_entry_bit, show 1 <<< pendingWord.log2 = bit from rfl, hxor, hLevel]
      rfl
    obtain ⟨c, hc, hParent, hcMem, hcRegs⟩ := entry_generator_write_parent_frame parent hFit h hbKeep
      (by rw [hb]; exact haMem.trans prep.memory) hbFrame
    apply WP.of_execWithin hc
    have hcMask : c.regs mask = maskWord := by
      rw [hcRegs mask (by decide), hb]
      exact (haOther mask (by decide) (by decide) (by decide) (by decide)).trans hmask
    have hcDst : c.regs dst = dstWord := by
      rw [hcRegs dst (by decide), hb]
      exact (haOther dst (by decide) (by decide) (by decide) (by decide)).trans hdst
    have hcBit : c.regs argC = bit := by rw [hcRegs argC (by decide), hb]; exact haBit
    have hcTwo : c.regs two = 2 := by rw [hcRegs two (by decide), hb]; exact (haOther two (by decide) (by decide) (by decide) (by decide)).trans htwo
    have hcOr : Fits W (maskWord ||| bit) := Nat.or_lt_two_pow hMaskFit hBitFit
    have hcLevel : c.regs level + 6 = layout.descriptorEnd - 6 * tail.length := by
      rw [hcRegs level (by decide), hb]
      change a.regs level + 6 = _
      rw [haOther level (by decide) (by decide) (by decide) (by decide)]
      exact hNext
    wram_exec [hcMask, hcDst, hcBit, hcTwo, hcOr, hdstFit]
    apply WP.name
    intro d hd
    have hdKeep (i : Fin 50) (hi : (i.val < 12 ∨ 27 ≤ i.val) ∧ i.val ≤ 35) : d.regs i = x.regs i := by
      rw [hd, Data.set_regs_of_ne, Data.set_regs_of_ne, hcRegs]
      · exact hbKeep i hi
      all_goals
        intro e
        have hv := congrArg Fin.val e
        norm_num [addr, dst, mask] at hv
        omega
    obtain ⟨y, hy, hyFp, hyRun, hyStream, hyFrames, hyMem⟩ := entry_generator_push_after_setup hFit h hstep
      (by rw [hd]; change Fits W (c.regs level + 6); rw [hcLevel]; exact hFit.descriptorEnd.of_le (Nat.sub_le _ _))
      (fun p hp => by rw [hd]; exact hcMem p hp) hdKeep
      (fun i => by rw [hd]; exact hParent i)
      (by rw [hd]; change EntryGeneratorFrame.mk (c.regs level + 6) (maskWord ||| bit) (dstWord + 2) 0 0 0 = _
          rw [hcLevel]; rfl)
    apply WP.of_execWithin hy
    exact ⟨by omega, hyFp, hyRun, hyStream, hyFrames, hyMem⟩
  obtain ⟨y, hy, hyFp, hyRun, hyStream, hyFrames, hyMem⟩ := hlocal
  have he := entry_generator_prepared_dispatch prep hp hz hzero hone htag0
    (by simpa only [ite_eq_right htag1] using hy)
  refine ⟨y, he.mono (by omega), entry_generator_push_effect h hstep
    (fun i hi => he.regs_eq (generate_entry_step_preserves hi)) hyFp hyRun hyStream hyFrames hyMem⟩

private def entryGeneratorStepCost (top : ℕ) : ℕ := 8 * (top + 1) + 80

private theorem entry_generator_step_effect {W : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x}
    (hFit : layout.IsValid W) (h : EntryGeneratorState W layout (job :: jobs) emitted x) :
    ∃ y, ExecWithin W generateEntryStep x y (entryGeneratorStepCost layout.top) ∧
      EntryGeneratorEffect layout job jobs x y := by
  have mono {m : ℕ} (hm : m ≤ 80) (q : ∃ y, ExecWithin W generateEntryStep x y m ∧
      EntryGeneratorEffect layout job jobs x y) :
      ∃ y, ExecWithin W generateEntryStep x y (entryGeneratorStepCost layout.top) ∧
        EntryGeneratorEffect layout job jobs x y := by
    obtain ⟨y, hy, hEffect⟩ := q
    exact ⟨y, hy.mono (hm.trans (Nat.le_add_left ..)), hEffect⟩
  cases job with
  | descend levels m d =>
    cases levels with
    | nil => exact mono (by decide) (entry_generator_terminal_effect m d hFit h)
    | cons row tail =>
      by_cases h0 : row 0 = 0
      · exact mono (by decide) (entry_generator_keep_effect row tail m d hFit h h0)
      by_cases h1 : row 0 = 1
      · exact mono (by decide) (entry_generator_begin_child_effect row tail m d hFit h h1)
      · exact mono (by decide) (entry_generator_begin_lower_effect row tail m d hFit h h0 h1)
  | finishChild row tail m d => exact mono (by decide) (entry_generator_finish_child_effect row tail m d hFit h)
  | finishBase row tail m d => exact mono (by decide) (entry_generator_finish_base_effect row tail m d hFit h)
  | terms row tail m d p c =>
    by_cases hn : p = 0
    · subst p
      have ⟨h0, h1⟩ := h.tags _ (List.mem_cons_self ..)
      exact mono (by decide) (entry_generator_done_terms_effect row tail m d c hFit h h0 h1)
    · exact entry_generator_begin_term_effect row tail m d p c hFit h hn
  | finishTerm row tail m d p c => exact mono (by decide) (entry_generator_finish_term_effect row tail m d p c hFit h)

set_option maxHeartbeats 1200000 in
open DesignPIR.Lib.Tables in
private theorem entry_generator_initialize_exec {W : ℕ} {layout : EntryGeneratorLayout} {x : Data 50}
    (hFit : layout.IsValid W)
    (ht : x.regs top = layout.top) (hl : x.regs levelBase = layout.descriptorBase)
    (he : x.regs levelEnd = layout.descriptorEnd)
    (hf : x.regs frameBase = layout.frameBase) (hs : x.regs streamBase = layout.streamBase)
    (hC : EntryLevelConstants x) (hd : entryRecordsAt x layout.descriptorBase layout.descriptors)
    (hReady : entryGeneratorReady W layout.top layout.descriptors (x.regs inputMask))
    (hSpace : 8 * (entryWordsFromLevels layout.descriptors (x.regs inputMask) 0).length ≤ layout.streamWords) :
    ∃ y, ExecWithin W initializeEntryGenerator x y 21 ∧
      EntryGeneratorState W layout [.descend layout.descriptors (x.regs inputMask) 0] [] y ∧
      EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamWords x y := by
  let job := EntryGeneratorJob.descend layout.descriptors (x.regs inputMask) 0
  have hLevel : (job.frameAt layout.descriptorEnd).level = layout.descriptorBase := by
    change layout.descriptorBase + 6 * layout.descriptors.length - 6 * layout.descriptors.length = _
    exact Nat.add_sub_cancel _ _
  have hOne : x.regs one = 1 := hC.hOne
  have hZero : x.regs zero = 0 := hC.hZero
  unfold initializeEntryGenerator
  wram_exec [hZero]
  apply WP.name
  intro a ha
  have haOne : a.regs one = 1 := by rw [ha]; exact hOne
  have haFrame : a.regs frame = layout.frameBase := by rw [ha]; exact hf
  have haMem : a.mem = x.mem := by rw [ha]; rfl
  obtain ⟨b, hb, hbFrame, hbMem, hbRegs⟩ := write_entry_frame_exec haOne (by
    rw [haFrame]
    exact hFit.frameEnd.of_le (by unfold EntryGeneratorLayout.frameWords; omega))
  apply WP.of_execWithin hb
  wram_exec [hbRegs one (by decide), haOne]
  let y := b.set running 1
  have hy : y = b.set running 1 := rfl
  change EntryGeneratorState W layout [job] [] y ∧ EntryFrame layout.frameBase layout.frameWords
    layout.streamBase layout.streamWords x y
  have hKeep (i : Fin 50) (hi : generatorStableRegister i) : y.regs i = x.regs i := by
    rw [hy, Data.set_regs_of_ne, hbRegs, ha]
    repeat' rw [Data.set_regs_of_ne]
    all_goals
      intro e
      have hv := congrArg Fin.val e
      norm_num [addr, running, streamNext, frame, level, mask, dst, phase, pending, selected] at hv
      unfold generatorStableRegister at hi
      omega
  have hyFrame : y.regs frame = layout.frameBase := by
    rw [hy, Data.set_regs_of_ne (by decide), hbRegs frame (by decide)]
    exact haFrame
  have hyStream : y.regs streamNext = layout.streamBase := by
    rw [hy, Data.set_regs_of_ne (by decide), hbRegs streamNext (by decide), ha]
    exact hs
  have hyRun : y.regs running = 1 := by rw [hy]; rfl
  have hyMem : y.mem = b.mem := by rw [hy]; rfl
  have hFrameSpec : EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamWords x y := by
    intro p hp _
    have hr : OutsideWords (a.regs frame) 6 p := by
      rw [haFrame]
      unfold OutsideWords at hp ⊢
      unfold EntryGeneratorLayout.frameWords at hp
      omega
    rw [hyMem, hbMem _ hr, haMem]
  refine ⟨⟨(hKeep _ (by decide)).trans ht, (hKeep _ (by decide)).trans hf, (hKeep _ (by decide)).trans hs,
    (hKeep _ (by decide)).trans hl, (hKeep _ (by decide)).trans he, hyRun, ?_, ?_,
    ⟨(hKeep _ (by decide)).trans hOne, (hKeep _ (by decide)).trans hZero,
      (hKeep _ (by decide)).trans hC.hTwo, (hKeep _ (by decide)).trans hC.hFour,
      (hKeep _ (by decide)).trans hC.hSix⟩, ?_, ?_, entry_records_at_nil _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hFrameSpec⟩
  · simpa only [List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hyFrame
  · simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero] using hyStream
  · intro i k
    have hidx : 6 * i.val + k.val < 6 * layout.descriptors.length := by have := i.isLt; have := k.isLt; omega
    rw [Nat.add_assoc, hFrameSpec _ (outside_words_of_disjoint hFit.sepDescriptorFrame.symm hidx)
      (outside_words_of_disjoint hFit.sepDescriptorStream.symm hidx), ← Nat.add_assoc]
    exact hd i k
  · change entryRecordsAt y layout.frameBase (entryJobFrames layout [job])
    apply entry_records_at_singleton
    intro k
    have hData : entryFrameRegs a = job.frameAt layout.descriptorEnd := by
      rw [ha]
      change EntryGeneratorFrame.mk (x.regs levelBase) (x.regs inputMask) 0 0 0 0 = _
      rw [hl]
      exact congrArg (fun l => EntryGeneratorFrame.mk l (x.regs inputMask) 0 0 0 0) hLevel.symm
    rw [hyMem, ← haFrame, hbFrame, hData]
  · simpa only [List.length_nil, Nat.zero_add, List.flatMap_cons, List.flatMap_nil, List.append_nil, EntryGeneratorJob.words] using hSpace
  · exact List.pairwise_singleton _ _
  · intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact List.suffix_rfl
  · intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact hReady
  · intro a ha
    rw [List.mem_singleton] at ha
    subst a
    trivial
  · intro a ha
    rw [List.mem_singleton] at ha
    subst a
    exact Nat.zero_le _

open DesignPIR.Lib.Tables in
private theorem entry_generator_run_levels_exec {W : ℕ} {layout : EntryGeneratorLayout} {x : Data 50}
    (hFit : layout.IsValid W)
    (ht : x.regs top = layout.top) (hl : x.regs levelBase = layout.descriptorBase)
    (he : x.regs levelEnd = layout.descriptorEnd)
    (hf : x.regs frameBase = layout.frameBase) (hs : x.regs streamBase = layout.streamBase)
    (hC : EntryLevelConstants x) (hd : entryRecordsAt x layout.descriptorBase layout.descriptors)
    (hReady : entryGeneratorReady W layout.top layout.descriptors (x.regs inputMask))
    (hSpace : 8 * (entryWordsFromLevels layout.descriptors (x.regs inputMask) 0).length ≤ layout.streamWords) :
    let words := entryWordsFromLevels layout.descriptors (x.regs inputMask) 0
    ∃ y, ExecWithin W entryGeneratorFromLevelsCode x y
        (entryLevelIterations layout.descriptors * (entryGeneratorStepCost layout.top + 2) + 23) ∧
      y.regs streamNext = layout.streamBase + 8 * words.length ∧
      entryRecordsAt y layout.streamBase words ∧
      EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamWords x y := by
  obtain ⟨a, ha, hState, hFrame⟩ := entry_generator_initialize_exec hFit ht hl he hf hs hC hd hReady hSpace
  let I jobs emitted b := EntryGeneratorState W layout jobs emitted b ∧
    EntryFrame layout.frameBase layout.frameWords layout.streamBase layout.streamWords x b
  have hRunning (jobs : List EntryGeneratorJob) (emitted : List (Fin 8 → ℕ)) (b : Data 50) (h : I jobs emitted b) :
      (Cond.lt zero running).Holds b ↔ jobs ≠ [] := by
    rw [Cond.holds_lt, h.1.constants.2.1, h.1.running_eq]
    cases jobs <;> simp
  have hStep (job : EntryGeneratorJob) (jobs : List EntryGeneratorJob) (emitted : List (Fin 8 → ℕ))
      (b : Data 50) (h : I (job :: jobs) emitted b) :
      ∃ c, ExecWithin W generateEntryStep b c (entryGeneratorStepCost layout.top) ∧
        I (job.step.2 ++ jobs) (emitted ++ job.step.1) c := by
    obtain ⟨c, hc, heffect⟩ := entry_generator_step_effect hFit h.1
    obtain ⟨hcState, hcFrame⟩ := entry_generator_effect_state hFit h.1 heffect
    exact ⟨c, hc, hcState, fun p hp hq => (hcFrame p hp hq).trans (h.2 p hp hq)⟩
  obtain ⟨y, hy, hyState, hyFrame⟩ := entry_generator_loop_of_step I hRunning hStep _ _ _ ⟨hState, hFrame⟩
  have he := ha.seq hy
  have hExec : ExecWithin W entryGeneratorFromLevelsCode x y
      (entryLevelIterations layout.descriptors * (entryGeneratorStepCost layout.top + 2) + 23) := by
    apply he.mono
    simp only [entryGeneratorWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, EntryGeneratorJob.iterations]
    omega
  refine ⟨y, hExec, ?_, ?_, hyFrame⟩
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, EntryGeneratorJob.words] using hyState.stream_eq
  · simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, EntryGeneratorJob.words] using hyState.emitted_at

private theorem entry_level_records_of_words {base : ℕ} {x : Data 50} (rows : List EntryLevel)
    (h : Block.HoldsList base (rows.flatMap EntryLevel.words) x.mem) :
    entryRecordsAt x base (rows.map EntryLevel.record) := by
  induction rows generalizing base with
  | nil => exact entry_records_at_nil _ _
  | cons row tail ih =>
    rw [List.flatMap_cons, Block.holdsList_append_iff, EntryLevel.length_words] at h
    obtain ⟨hHead, hTail⟩ := h
    change entryRecordsAt x base ([row.record] ++ tail.map EntryLevel.record)
    apply entry_records_at_append
    · apply entry_records_at_singleton
      intro k
      have h := hHead.get k.val (row.length_words.symm ▸ k.isLt)
      fin_cases k <;> exact h
    · simpa only [List.length_singleton, Nat.mul_one] using ih hTail

private theorem entry_stream_at_of_records {top base : ℕ} {x : Data 50} {stream : List (EntryInstruction top)}
    (h : entryRecordsAt x base (stream.map EntryInstruction.words)) : EntryStreamAt x base stream := by
  intro i k
  have hi : i.val < (stream.map EntryInstruction.words).length := by
    simpa only [List.length_map] using i.isLt
  simpa only [List.get_eq_getElem, List.getElem_map] using h ⟨i.val, hi⟩ k

/-- A time bound for generating a complete entry stream from a decoded trace. -/
def entryGeneratorCost (bottom depth : ℕ) : ℕ :=
  let top := bottom + depth
  let branch := depth + loweringCount bottom depth
  entryLevelsCost bottom depth + (3 * branch + 1) * (2 * top) ^ (top ^ 2 / 2) *
    (entryGeneratorStepCost top + 2) + 30

set_option maxHeartbeats 1500000 in
/-- Starting from the decoded preorder workspace, generate the exact postfix stream
for one terminal and query mask. The three scratch intervals bound all changes to memory. -/
theorem entry_generator_code_exec {W j jStar tree modBase dest frameAddr streamAddr streamSpace : ℕ}
    {labels : TruncationLabels j jStar} (x : Data 50) (construction : TruncationConstruction labels)
    (hvalid : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar)))
    (hb : x.regs bottom = jStar) (ht : x.regs top = jStar + (j - jStar)) (ho : x.regs ordinal = ν.val)
    (hm : x.regs inputMask = entryMask u)
    (hTree : x.regs treeBase = tree) (hMod : x.regs modulusBase = modBase)
    (hLevel : x.regs levelBase = dest) (hFrame : x.regs frameBase = frameAddr) (hStream : x.regs streamBase = streamAddr)
    (hnum : EntryLevelsFit W (jStar + (j - jStar)))
    (hWidth : lagrangeWidth (jStar + (j - jStar)) < W)
    (hpath : Block.HoldsList tree (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords x.mem)
    (hmod : EntryModuliAt modBase (jStar + (j - jStar)) x.mem)
    (hvalues : ∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords, Fits W v)
    (htf : Fits W (tree + nodeWorkspaceWords jStar (j - jStar)))
    (hmf : Fits W (modBase + jStar + (j - jStar)))
    (hdf : Fits W (dest + 6 * entryLevelCount jStar (j - jStar)))
    (hff : Fits W (frameAddr + 6 * (entryLevelCount jStar (j - jStar) + 1)))
    (hsf : Fits W (streamAddr + streamSpace))
    (hsepT : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) tree (nodeWorkspaceWords jStar (j - jStar)))
    (hsepM : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) modBase (jStar + (j - jStar) + 1))
    (hsepDF : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)))
    (hsepDS : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) streamAddr streamSpace)
    (hsepFS : DisjointWords frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)) streamAddr streamSpace)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ streamSpace) :
    ∃ y, ExecWithin W entryGeneratorCode x y (entryGeneratorCost jStar (j - jStar)) ∧
      y.regs streamNext = streamAddr + 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ∧
      EntryStreamAt y streamAddr (entryStream (pathEntryPlan construction η ν u) 0) ∧
      (∀ p, OutsideWords dest (6 * entryLevelCount jStar (j - jStar)) p →
        OutsideWords frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)) p →
        OutsideWords streamAddr streamSpace p → y.mem p = x.mem p) := by
  let depth := j - jStar
  let topStage := jStar + depth
  let trace := (construction.label η).val
  let child : Fin (2 ^ depth) := ν
  let path := decodedPathOfTrace depth trace
  let rows := entryBranchLevels jStar depth path child
  let stream := entryStream (pathEntryPlan construction η ν u) 0
  let layout : EntryGeneratorLayout := ⟨topStage, rows.map EntryLevel.record, dest, frameAddr, streamAddr, streamSpace⟩
  have hshape := entry_path_shape_of_trace depth trace
  have hlen : layout.descriptors.length = entryLevelCount jStar depth := by
    change (rows.map EntryLevel.record).length = _
    rw [List.length_map]
    exact entry_branch_levels_length hshape child
  have hword (v : ℕ) (h : v ≤ 7) : Fits W v := hnum.scalar.of_le (by omega)
  have h0 := hword 0 (by decide)
  have h1 := hword 1 (by decide)
  have h2 := hword 2 (by decide)
  have h4 := hword 4 (by decide)
  have h5 := hword 5 (by decide)
  have h6 := hword 6 (by decide)
  have h7 := hword 7 (by decide)
  have hWidth' : topStage + 1 < W := by
    have hl : topStage + 1 < 2 ^ (topStage + 1) := Nat.lt_two_pow_self
    change 2 ^ (topStage + 1) - 1 < W at hWidth
    omega
  have hDegree : Fits W (stageFieldDegree topStage) := hnum.scalar.of_le (by
    change 4 * (topStage + 1) ≤ 12 * (topStage + 1) ^ 2 + 32
    nlinarith [Nat.zero_le topStage])
  have hSlots : Fits W (2 * layout.descriptors.length + 2) := by
    rw [hlen, entry_level_count_eq]
    have hp := loweringCount_le jStar depth
    have hh := Nat.div_le_self (topStage ^ 2) 2
    have hd : depth ≤ topStage := Nat.le_add_left _ _
    apply hnum.scalar.of_le
    change 2 * (depth + loweringCount jStar depth) + 2 ≤ 12 * (topStage + 1) ^ 2 + 32
    change loweringCount jStar depth ≤ topStage ^ 2 / 2 at hp
    nlinarith
  have hFit : layout.IsValid W := by
    refine ⟨hWidth, hWidth', hSlots, ?_, ?_, hsf, ?_, ?_, ?_⟩
    · unfold EntryGeneratorLayout.descriptorEnd
      rw [hlen]
      exact hdf
    · unfold EntryGeneratorLayout.frameWords
      rw [hlen]
      exact hff
    · unfold EntryGeneratorLayout.frameWords
      rw [hlen]
      exact hsepDF
    · rw [hlen]
      exact hsepDS
    · unfold EntryGeneratorLayout.frameWords
      rw [hlen]
      exact hsepFS
  unfold entryGeneratorCode
  wram_exec [h0, h1, h2, h4, h5, h6, h7]
  apply WP.name
  intro a ha
  have haKeep (i : Fin 50) (hi : i.val < 9) : a.regs i = x.regs i := by
    rw [ha]
    repeat' rw [Data.set_regs_of_ne]
    all_goals
      intro e
      have hv := congrArg Fin.val e
      norm_num [one, zero, two, four, five, six, seven] at hv
      omega
  have haMem : a.mem = x.mem := by rw [ha]; rfl
  have haConst : EntryLevelConstants a := by
    constructor <;> rw [ha] <;> rfl
  obtain ⟨b, hb', hbEnd, _, hbData, hbMem, hbKeep⟩ := entry_levels_code_exec a path child hshape hnum haConst
    ((haKeep _ (by decide)).trans hb) ((haKeep _ (by decide)).trans ht) ((haKeep _ (by decide)).trans ho)
    ((haKeep _ (by decide)).trans hTree) ((haKeep _ (by decide)).trans hMod) ((haKeep _ (by decide)).trans hLevel)
    (haMem.symm ▸ hpath) (haMem.symm ▸ hmod) hvalues htf hmf hdf hsepT hsepM
  apply WP.of_execWithin hb'
  have hKeep (i : Fin 50) (hi : i.val < 9) : b.regs i = x.regs i :=
    (hbKeep i (Or.inl (by omega))).trans (haKeep i hi)
  have hc : EntryLevelConstants b := ⟨(hbKeep _ (by decide)).trans haConst.hOne,
    (hbKeep _ (by decide)).trans haConst.hZero, (hbKeep _ (by decide)).trans haConst.hTwo,
    (hbKeep _ (by decide)).trans haConst.hFour, (hbKeep _ (by decide)).trans haConst.hFive,
    (hbKeep _ (by decide)).trans haConst.hSix, (hbKeep _ (by decide)).trans haConst.hSeven⟩
  have hbMask := (hKeep inputMask (by decide)).trans hm
  have hd : entryRecordsAt b layout.descriptorBase layout.descriptors := entry_level_records_of_words rows hbData
  have hready : entryGeneratorReady W topStage layout.descriptors (b.regs inputMask) := by
    rw [hbMask, entry_mask_eq_finset_position_mask]
    exact entryGeneratorReadyFor_of_trace (fun word i hi => ((descending_entry_bits_spec word).2 i).mp hi)
      trace child u hWidth hDegree
  have hWords : entryWordsFromLevels layout.descriptors (b.regs inputMask) 0 = stream.map EntryInstruction.words := by
    rw [hbMask]
    exact entry_words_path_entry_plan construction hvalid η ν u 0
  have hWork : entryLevelIterations layout.descriptors ≤
      (3 * (depth + loweringCount jStar depth) + 1) * (2 * topStage) ^ (topStage ^ 2 / 2) :=
    entry_path_generator_iterations_le construction hvalid η ν u
  obtain ⟨y, hy, hyEnd, hyData, hyFrame⟩ := entry_generator_run_levels_exec hFit
    ((hKeep _ (by decide)).trans ht) ((hKeep _ (by decide)).trans hLevel)
    (by unfold EntryGeneratorLayout.descriptorEnd; rwa [hlen]) ((hKeep _ (by decide)).trans hFrame)
    ((hKeep _ (by decide)).trans hStream) hc hd hready
    (by rw [hWords, List.length_map]; exact hSpace)
  apply WP.of_execWithin hy
  rw [hWords, List.length_map] at hyEnd
  rw [hWords] at hyData
  refine ⟨?_, hyEnd, entry_stream_at_of_records hyData, ?_⟩
  · have hTime := Nat.mul_le_mul_right (entryGeneratorStepCost topStage + 2) hWork
    simp only [entryGeneratorCost, entryGeneratorStepCost, layout, topStage, depth, Nat.add_assoc] at hTime ⊢
    omega
  · intro p hD hF hS
    have hOutside : OutsideWords layout.frameBase layout.frameWords p := by
      unfold EntryGeneratorLayout.frameWords
      rwa [hlen]
    rw [hyFrame p hOutside hS, hbMem p hD, haMem]


/-! ## Entry generation within an address frontier -/

private theorem generator_seq_bounded {W L n : ℕ} {a b : Code Basis.standard 50} {x y : Data 50}
    (h : Exec W (.seq a b) x y n)
    (ha : ∀ {z m}, Exec W a x z m → ExecBoundedExact W L a x z m)
    (hb : ∀ {z m k}, Exec W a x z m → Exec W b z y k → ExecBoundedExact W L b z y k) :
    ExecBoundedExact W L (.seq a b) x y n := by
  cases h with
  | seq hx hy => exact .seq (ha hx) (hb hx hy)

private theorem generator_op_bounded {W L n : ℕ} {o : Op Basis.standard 50} {x y : Data 50}
    (h : Exec W (.op o) x y n) (hAddr : o.BoundedAccess L x) :
    ExecBoundedExact W L (.op o) x y n := by
  cases h with
  | op he => exact .op hAddr he

private theorem generator_add_result {W n : ℕ} {d a b : Fin 50} {x y : Data 50}
    (h : Exec W (.op (.bin .add d a b)) x y n) : y = x.set d (x.regs a + x.regs b) := by
  cases h with
  | op h =>
    rw [Op.eval_bin, Data.put_eq_some] at h
    exact h.2.symm

private def generatorMemoryOp (load : Bool) (cursor reg : Fin 50) : Op Basis.standard 50 :=
  if load then .load reg cursor else .store cursor reg

private def generatorAccessSequence (load : Bool) (cursor : Fin 50) (advanceAfter : Bool) :
    Fin 50 → List (Fin 50) → Code Basis.standard 50
  | reg, [] =>
    if advanceAfter then
      .seq (.op (generatorMemoryOp load cursor reg)) (.op (.bin .add cursor cursor one))
    else .op (generatorMemoryOp load cursor reg)
  | reg, next :: rest =>
    .seq (.op (generatorMemoryOp load cursor reg))
      (.seq (.op (.bin .add cursor cursor one)) (generatorAccessSequence load cursor advanceAfter next rest))

private theorem generator_access_bounded {W L n : ℕ} {x y : Data 50}
    {load : Bool} {cursor reg : Fin 50}
    (h : Exec W (.op (generatorMemoryOp load cursor reg)) x y n) (hAddr : x.regs cursor < L) :
    ExecBoundedExact W L (.op (generatorMemoryOp load cursor reg)) x y n := by
  apply generator_op_bounded h
  cases load <;> exact hAddr

private theorem generator_access_code_preserves {load : Bool} {cursor reg i : Fin 50} (h : reg ≠ i) :
    (Code.op (generatorMemoryOp load cursor reg)).Preserves i := by
  cases load
  · simp [generatorMemoryOp, Code.Preserves, Op.dest]
  · simpa [generatorMemoryOp, Code.Preserves, Op.dest] using h

private theorem generator_access_sequence_bounded {W L n : ℕ} {x y : Data 50}
    {load advanceAfter : Bool} {cursor first : Fin 50} {tail : List (Fin 50)}
    (h : Exec W (generatorAccessSequence load cursor advanceAfter first tail) x y n)
    (hc : cursor ≠ one) (hone : x.regs one = 1)
    (hf : first ≠ cursor ∧ first ≠ one ∨ load = false)
    (ht : ∀ reg ∈ tail, reg ≠ cursor ∧ reg ≠ one ∨ load = false)
    (hend : x.regs cursor + (tail.length + 1) ≤ L) :
    ExecBoundedExact W L (generatorAccessSequence load cursor advanceAfter first tail) x y n := by
  induction tail generalizing x n first with
  | nil =>
    have hAddr : x.regs cursor < L := by simpa using hend
    cases advanceAfter
    · exact generator_access_bounded h hAddr
    · exact generator_seq_bounded h (fun hx => generator_access_bounded hx hAddr)
        (fun _ hy => .of_exec_regOnly trivial hy)
  | cons reg tail ih =>
    rw [generatorAccessSequence] at h ⊢
    apply generator_seq_bounded h (fun hx => generator_access_bounded hx (by simp only [List.length_cons] at hend; omega))
    intro a m k ha hb
    have hpres (i : Fin 50) (hi : i = cursor ∨ i = one) :
        a.regs i = x.regs i := by
      apply ha.regs_eq
      rcases hf with hr | hz
      · exact generator_access_code_preserves (hi.elim (fun hi => hi ▸ hr.1) (fun hi => hi ▸ hr.2))
      · subst load
        simp [generatorMemoryOp, Code.Preserves, Op.dest]
    apply generator_seq_bounded hb (fun hx => .of_exec_regOnly trivial hx)
    intro b m' k' hab htail
    have hbe := generator_add_result hab
    have hbOne : b.regs one = 1 := by
      rw [hbe, Data.set_regs_of_ne hc.symm, hpres one (Or.inr rfl)]
      exact hone
    apply ih htail hbOne (ht reg (List.mem_cons_self ..))
      (fun d hd => ht d (List.mem_cons_of_mem _ hd))
    rw [hbe, Data.set_regs_self, hpres cursor (Or.inl rfl), hpres one (Or.inr rfl), hone]
    simp only [List.length_cons] at hend
    omega

private theorem generator_frame_or_level_access_bounded {W L n : ℕ} {x y : Data 50}
    {load : Bool} {base first : Fin 50} {tail : List (Fin 50)}
    (h : Exec W (.seq (.op (.copy addr base)) (generatorAccessSequence load addr false first tail)) x y n)
    (hone : x.regs one = 1) (hf : first ≠ addr ∧ first ≠ one ∨ load = false)
    (ht : ∀ reg ∈ tail, reg ≠ addr ∧ reg ≠ one ∨ load = false)
    (hend : x.regs base + (tail.length + 1) ≤ L) :
    ExecBoundedExact W L (.seq (.op (.copy addr base)) (generatorAccessSequence load addr false first tail)) x y n := by
  apply generator_seq_bounded h (fun hx => .of_exec_regOnly trivial hx)
  intro z m k hz hr
  obtain ⟨rfl, rfl⟩ := hz.unique Exec.copy
  apply generator_access_sequence_bounded hr (by decide) hone hf ht
  exact hend

private theorem generator_read_frame_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W readEntryFrame x y n) (hone : x.regs one = 1)
    (hend : x.regs frame + 6 ≤ L) : ExecBoundedExact W L readEntryFrame x y n := by
  change Exec W (.seq (.op (.copy addr frame))
    (generatorAccessSequence true addr false level [mask, dst, phase, pending, selected])) x y n at h
  apply generator_frame_or_level_access_bounded h hone (by decide) _ hend
  decide

private theorem generator_read_level_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W readEntryLevel x y n) (hone : x.regs one = 1)
    (hend : x.regs level + 6 ≤ L) : ExecBoundedExact W L readEntryLevel x y n := by
  change Exec W (.seq (.op (.copy addr level))
    (generatorAccessSequence true addr false tag [argA, argB, degree, modulus, point])) x y n at h
  apply generator_frame_or_level_access_bounded h hone (by decide) _ hend
  decide

private theorem generator_write_frame_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W writeEntryFrame x y n) (hone : x.regs one = 1)
    (hend : x.regs frame + 6 ≤ L) : ExecBoundedExact W L writeEntryFrame x y n := by
  change Exec W (.seq (.op (.copy addr frame))
    (generatorAccessSequence false addr false level [mask, dst, phase, pending, selected])) x y n at h
  exact generator_frame_or_level_access_bounded h hone (Or.inr rfl) (fun _ _ => Or.inr rfl) hend

private theorem generator_emit_record_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W emitEntryRecord x y n) (hone : x.regs one = 1)
    (hend : x.regs streamNext + 8 ≤ L) : ExecBoundedExact W L emitEntryRecord x y n := by
  change Exec W (generatorAccessSequence false streamNext true tag [dst, argA, argB, argC, degree, modulus, point]) x y n at h
  exact generator_access_sequence_bounded h (by decide) hone (Or.inr rfl) (fun _ _ => Or.inr rfl) hend

private def generatorRegPrefix (parts : List (Code Basis.standard 50)) (rest : Code Basis.standard 50) :
    Code Basis.standard 50 :=
  parts.foldr Code.seq rest

private theorem generator_prefix_bounded {W L n : ℕ} {x y : Data 50}
    (parts : List (Code Basis.standard 50)) {rest : Code Basis.standard 50} (kept : List (Fin 50))
    (h : Exec W (generatorRegPrefix parts rest) x y n)
    (hReg : ∀ part ∈ parts, IsRegOnlyCode part)
    (hKeep : ∀ part ∈ parts, ∀ i ∈ kept, part.Preserves i)
    (hRest : ∀ {z m}, (∀ i ∈ kept, z.regs i = x.regs i) →
      Exec W rest z y m → ExecBoundedExact W L rest z y m) :
    ExecBoundedExact W L (generatorRegPrefix parts rest) x y n := by
  induction parts generalizing x n with
  | nil => exact hRest (fun _ _ => rfl) h
  | cons part parts ih =>
    change Exec W (.seq part (generatorRegPrefix parts rest)) x y n at h
    apply generator_seq_bounded h (fun hz => .of_exec_regOnly (hReg part (List.mem_cons_self ..)) hz)
    intro z m k hz hl
    apply ih hl (fun o ho => hReg o (List.mem_cons_of_mem _ ho))
      (fun o ho => hKeep o (List.mem_cons_of_mem _ ho))
    intro a p ha he
    apply hRest (fun i hi => (ha i hi).trans ?_) he
    exact hz.regs_eq (hKeep part (List.mem_cons_self ..) i hi)

private theorem generator_push_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W pushEntryFrame x y n) (hone : x.regs one = 1) (hsix : x.regs six = 6)
    (hend : x.regs frame + 12 ≤ L) : ExecBoundedExact W L pushEntryFrame x y n := by
  unfold pushEntryFrame at h ⊢
  apply generator_seq_bounded h (fun hz => .of_exec_regOnly trivial hz)
  intro z m k hz hl
  have he := generator_add_result hz
  have hframe : z.regs frame = x.regs frame + 6 := by rw [he, Data.set_regs_self, hsix]
  have ho : z.regs one = 1 := by rw [he, Data.set_regs_of_ne (by decide : one ≠ frame)]; exact hone
  refine generator_prefix_bounded
    [ram[level ← level + six], ram[phase ← zero], ram[pending ← zero], ram[selected ← zero]]
    [frame, one] hl (by decide) (by decide) ?_
  intro a p ha hw
  apply generator_write_frame_bounded hw
  · exact (ha one (by simp)).trans ho
  · have hp := ha frame (by simp)
    omega

private theorem generator_emit_then_pop_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W (.seq emitEntryRecord popEntryFrame) x y n) (hone : x.regs one = 1)
    (hend : x.regs streamNext + 8 ≤ L) : ExecBoundedExact W L (.seq emitEntryRecord popEntryFrame) x y n :=
  generator_seq_bounded h (fun hz => generator_emit_record_bounded hz hone hend)
    (fun _ hl => .of_exec_regOnly (by decide) hl)

private theorem generator_emit_query_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W emitEntryQuery x y n) (hone : x.regs one = 1)
    (hend : x.regs streamNext + 8 ≤ L) : ExecBoundedExact W L emitEntryQuery x y n := by
  refine generator_prefix_bounded
    [ram[tag ← zero], ram[argA ← mask], ram[argB ← zero], ram[argC ← zero],
      ram[degree ← zero], ram[modulus ← zero], ram[point ← zero]]
    [streamNext, one] h (by decide) (by decide) ?_
  intro z m hz hr
  apply generator_emit_then_pop_bounded hr
  · exact (hz one (by simp)).trans hone
  · rwa [hz streamNext (by simp)]

private theorem generator_skip_level_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W skipEntryLevel x y n) (hone : x.regs one = 1)
    (hend : x.regs frame + 6 ≤ L) : ExecBoundedExact W L skipEntryLevel x y n := by
  refine generator_prefix_bounded [ram[level ← level + six]] [frame, one] h (by decide) (by decide) ?_
  intro z m hz hr
  apply generator_write_frame_bounded hr
  · exact (hz one (by simp)).trans hone
  · rwa [hz frame (by simp)]

private theorem generator_emit_resume_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W emitEntryAndResumeLower x y n) (hone : x.regs one = 1)
    (hFrame : x.regs frame + 6 ≤ L) (hStream : x.regs streamNext + 8 ≤ L) :
    ExecBoundedExact W L emitEntryAndResumeLower x y n := by
  unfold emitEntryAndResumeLower at h ⊢
  apply generator_seq_bounded h (fun hz => generator_emit_record_bounded hz hone hStream)
  intro z m k hz hr
  refine generator_prefix_bounded [ram[phase ← two]] [frame, one] hr (by decide) (by decide) ?_
  intro a p ha he
  apply generator_write_frame_bounded he
  · rw [ha one (by simp), hz.regs_eq (i := one) (by decide)]
    exact hone
  · rwa [ha frame (by simp), hz.regs_eq (i := frame) (by decide)]

private theorem generator_parent_then_child_bounded {W L n : ℕ}
    {middle : List (Code Basis.standard 50)} {x y : Data 50}
    (h : Exec W (.seq writeEntryFrame (generatorRegPrefix middle pushEntryFrame)) x y n)
    (hReg : ∀ part ∈ middle, IsRegOnlyCode part)
    (hKeep : ∀ part ∈ middle, ∀ i ∈ [frame, one, six], part.Preserves i)
    (hone : x.regs one = 1) (hsix : x.regs six = 6) (hend : x.regs frame + 12 ≤ L) :
    ExecBoundedExact W L (.seq writeEntryFrame (generatorRegPrefix middle pushEntryFrame)) x y n := by
  apply generator_seq_bounded h (fun hz => generator_write_frame_bounded hz hone (by omega))
  intro z m k hz hr
  refine generator_prefix_bounded middle [frame, one, six] hr hReg hKeep ?_
  intro a p ha he
  apply generator_push_bounded he
  · rw [ha one (by simp), hz.regs_eq (i := one) (by decide)]
    exact hone
  · rw [ha six (by simp), hz.regs_eq (i := six) (by decide)]
    exact hsix
  · rwa [ha frame (by simp), hz.regs_eq (i := frame) (by decide)]

private def entryChildAccess (L : ℕ) (x : Data 50) : Prop :=
  if (Cond.eq phase zero).Holds x then x.regs frame + 12 ≤ L else x.regs streamNext + 8 ≤ L

private theorem generator_child_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W generateEntryChild x y n) (hone : x.regs one = 1) (hsix : x.regs six = 6)
    (hAccess : entryChildAccess L x) : ExecBoundedExact W L generateEntryChild x y n := by
  unfold generateEntryChild at h ⊢
  dsimp only at h ⊢
  cases h with
  | branch_pos hc hp =>
    refine .branch_pos hc ?_
    refine generator_prefix_bounded [ram[phase ← one]] [frame, one, six] hp (by decide) (by decide) ?_
    intro z m hz hr
    refine generator_parent_then_child_bounded hr (middle := [
      .op (.copy (entryGeneratorRotateBank 1) argA), .op (.copy (entryGeneratorRotateBank 2) mask),
      .op (.copy (entryGeneratorRotateBank 3) argB), rotateMaskCode.rename entryGeneratorRotateBank,
      .op (.copy mask (entryGeneratorRotateBank 0))]) (by decide) (by decide) ?_ ?_ ?_
    · exact (hz one (by simp)).trans hone
    · exact (hz six (by simp)).trans hsix
    · rw [hz frame (by simp)]
      simpa only [entryChildAccess, ite_eq_left hc] using hAccess
  | branch_neg hc hp =>
    refine .branch_neg hc ?_
    refine generator_prefix_bounded
      [ram[tag ← one], ram[argA ← dst], ram[argB ← degree + four], ram[argC ← zero]]
      [streamNext, one] hp (by decide) (by decide) ?_
    intro z m hz hr
    apply generator_emit_then_pop_bounded hr
    · exact (hz one (by simp)).trans hone
    · rw [hz streamNext (by simp)]
      simpa only [entryChildAccess, ite_eq_right hc] using hAccess

private theorem generator_term_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W generateEntryTerm x y n) (hone : x.regs one = 1) (hsix : x.regs six = 6)
    (hend : x.regs frame + 12 ≤ L) : ExecBoundedExact W L generateEntryTerm x y n := by
  refine generator_prefix_bounded
    [entryHighestBit, ram[selected ← argB &&& argC], ram[selected ← selected / argC],
      ram[pending ← pending ^^^ argC], ram[phase ← #3]]
    [frame, one, six] h (by decide) (by decide) ?_
  intro z m hz hr
  refine generator_parent_then_child_bounded hr
    (middle := [ram[mask ← mask ||| argC], ram[dst ← dst + two]]) (by decide) (by decide) ?_ ?_ ?_
  · exact (hz one (by simp)).trans hone
  · exact (hz six (by simp)).trans hsix
  · rwa [hz frame (by simp)]

private def entryLowerAccess (L : ℕ) (x : Data 50) : Prop :=
  if (Cond.eq phase zero).Holds x then x.regs frame + 12 ≤ L
  else if (Cond.eq phase one).Holds x then x.regs frame + 6 ≤ L ∧ x.regs streamNext + 8 ≤ L
  else if (Cond.eq phase two).Holds x then (Cond.lt zero pending).Holds x → x.regs frame + 12 ≤ L
  else x.regs frame + 6 ≤ L ∧ x.regs streamNext + 8 ≤ L

private theorem generator_lower_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W generateEntryLower x y n) (hone : x.regs one = 1) (hsix : x.regs six = 6)
    (hAccess : entryLowerAccess L x) : ExecBoundedExact W L generateEntryLower x y n := by
  unfold generateEntryLower at h ⊢
  cases h with
  | branch_pos hg h =>
    refine .branch_pos hg ?_
    refine generator_prefix_bounded [ram[pending ← argA], ram[phase ← one]] [frame, one, six]
      h (by decide) (by decide) ?_
    intro z m hz hr
    refine generator_parent_then_child_bounded hr
      (middle := [ram[dst ← dst + one]]) (by decide) (by decide) ?_ ?_ ?_
    · exact (hz one (by simp)).trans hone
    · exact (hz six (by simp)).trans hsix
    · rw [hz frame (by simp)]
      simpa only [entryLowerAccess, ite_eq_left hg] using hAccess
  | branch_neg h0 h =>
    refine .branch_neg h0 ?_
    cases h with
    | branch_pos h1 h =>
      refine .branch_pos h1 ?_
      refine generator_prefix_bounded
        [ram[tag ← #3], ram[argA ← zero], ram[argB ← zero], ram[argC ← zero],
          ram[degree ← zero], ram[modulus ← zero], ram[point ← zero]]
        [frame, streamNext, one] h (by decide) (by decide) ?_
      intro z m hz hr
      have hEnd : x.regs frame + 6 ≤ L ∧ x.regs streamNext + 8 ≤ L := by
        simpa only [entryLowerAccess, ite_eq_right h0, ite_eq_left h1] using hAccess
      apply generator_emit_resume_bounded hr
      · exact (hz one (by simp)).trans hone
      · rw [hz frame (by simp)]
        exact hEnd.1
      · rw [hz streamNext (by simp)]
        exact hEnd.2
    | branch_neg h1 h =>
      refine .branch_neg h1 ?_
      cases h with
      | branch_pos h2 h =>
        refine .branch_pos h2 ?_
        cases h with
        | branch_pos hp h =>
          have hEnd : (Cond.lt zero pending).Holds x → x.regs frame + 12 ≤ L := by
            simpa only [entryLowerAccess, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2] using hAccess
          exact .branch_pos hp (generator_term_bounded h hone hsix (hEnd hp))
        | branch_neg hp h => exact .branch_neg hp (.of_exec_regOnly (by decide) h)
      | branch_neg h2 h =>
        refine .branch_neg h2 ?_
        refine generator_prefix_bounded
          [ram[tag ← two], ram[argA ← dst + two], ram[argB ← selected], ram[argC ← dst + one]]
          [frame, streamNext, one] h (by decide) (by decide) ?_
        intro z m hz hr
        have hEnd : x.regs frame + 6 ≤ L ∧ x.regs streamNext + 8 ≤ L := by
          simpa only [entryLowerAccess, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] using hAccess
        apply generator_emit_resume_bounded hr
        · exact (hz one (by simp)).trans hone
        · rw [hz frame (by simp)]
          exact hEnd.1
        · rw [hz streamNext (by simp)]
          exact hEnd.2

private structure EntryGeneratorFrontier (L : ℕ) (layout : EntryGeneratorLayout) : Prop where
  descriptors : layout.descriptorEnd ≤ L
  frames : layout.frameBase + layout.frameWords ≤ L
  stream : layout.streamBase + layout.streamWords ≤ L

private theorem entry_generator_step_frontier {W L : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x}
    (hFit : EntryGeneratorFrontier L layout) (h : EntryGeneratorState W layout (job :: jobs) emitted x) :
    x.regs frame + 6 ≤ L ∧ x.regs frame + 6 * job.step.2.length ≤ L ∧
      x.regs streamNext + 8 * job.step.1.length ≤ L := by
  have hFrame := entry_job_frame_bound h.ordered_levels h.suffix_levels
  have hAt : x.regs frame = layout.frameBase + 6 * jobs.length := by
    rw [h.frame_eq, List.length_cons, Nat.add_sub_cancel]
  have hFrameEnd := hFit.frames
  rw [EntryGeneratorLayout.frameWords] at hFrameEnd
  rw [List.length_cons] at hFrame
  have hNext : (job.step.2 ++ jobs).Pairwise (fun a b => a.levels.length < b.levels.length) := by
    obtain ⟨hn, hnLevels⟩ := entry_generator_job_step_levels job
    obtain ⟨ho, hsorted⟩ := List.pairwise_cons.mp h.ordered_levels
    exact List.pairwise_append.mpr ⟨hn, hsorted, fun a ha b hb => ((hnLevels a ha).1.length_le).trans_lt (ho b hb)⟩
  have hSuffix (j : EntryGeneratorJob) (hj : j ∈ job.step.2 ++ jobs) : j.levels <:+ layout.descriptors := by
    rcases List.mem_append.mp hj with hn | ht
    · exact ((entry_generator_job_step_levels job).2 j hn).1.trans (h.suffix_levels job (List.mem_cons_self ..))
    · exact h.suffix_levels j (List.mem_cons_of_mem _ ht)
  have hCount := entry_job_frame_bound hNext hSuffix
  rw [List.length_append] at hCount
  have hStream := h.stream_bound
  rw [List.flatMap_cons, entry_generator_job_step_words job, List.append_assoc, List.length_append] at hStream
  have hStreamEnd := hFit.stream
  rw [hAt, h.stream_eq]
  exact ⟨by omega, by omega, by omega⟩

private def entryGeneratorDispatchCode : Code Basis.standard 50 :=
  ram[
    if tag = zero then [⟪skipEntryLevel⟫] else [
      if tag = one then [⟪generateEntryChild⟫] else [⟪generateEntryLower⟫]
    ]
  ]

private def entryDispatchAccess (L : ℕ) (x : Data 50) : Prop :=
  if (Cond.eq tag zero).Holds x then x.regs frame + 6 ≤ L
  else if (Cond.eq tag one).Holds x then entryChildAccess L x
  else entryLowerAccess L x

private theorem generator_dispatch_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W entryGeneratorDispatchCode x y n) (hone : x.regs one = 1) (hsix : x.regs six = 6)
    (hAccess : entryDispatchAccess L x) : ExecBoundedExact W L entryGeneratorDispatchCode x y n := by
  unfold entryGeneratorDispatchCode at h ⊢
  cases h with
  | branch_pos hp h =>
    exact .branch_pos hp (generator_skip_level_bounded h hone
      (by simpa only [entryDispatchAccess, ite_eq_left hp] using hAccess))
  | branch_neg hp h =>
    refine .branch_neg hp ?_
    cases h with
    | branch_pos hq h =>
      exact .branch_pos hq (generator_child_bounded h hone hsix
        (by simpa only [entryDispatchAccess, ite_eq_right hp, ite_eq_left hq] using hAccess))
    | branch_neg hq h =>
      exact .branch_neg hq (generator_lower_bounded h hone hsix
        (by simpa only [entryDispatchAccess, ite_eq_right hp, ite_eq_right hq] using hAccess))

set_option maxHeartbeats 1000000 in
private theorem entry_generator_dispatch_access {W L : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x p z}
    {row : Fin 6 → ℕ} {tail : List (Fin 6 → ℕ)}
    (hFit : EntryGeneratorFrontier L layout) (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (hrow : job.levels = row :: tail) (prep : EntryGeneratorPrepared layout job row x p z) :
    entryDispatchAccess L z := by
  have ⟨hFrame, hNext, hStream⟩ := entry_generator_step_frontier hFit h
  have hTag0 : (Cond.eq tag zero).Holds z ↔ row 0 = 0 := by
    rw [Cond.holds_eq, prep.tag_eq, prep.keep zero (by decide), h.constants.2.1]
  have hTag1 : (Cond.eq tag one).Holds z ↔ row 0 = 1 := by
    rw [Cond.holds_eq, prep.tag_eq, prep.keep one (by decide), h.constants.1]
  have hPhase : z.regs phase = (job.frameAt layout.descriptorEnd).phase :=
    congrArg EntryGeneratorFrame.phase prep.snapshot
  have hPending : z.regs pending = (job.frameAt layout.descriptorEnd).pending :=
    congrArg EntryGeneratorFrame.pending prep.snapshot
  have hz := (prep.keep zero (by decide)).trans h.constants.2.1
  have ho := (prep.keep one (by decide)).trans h.constants.1
  have ht := (prep.keep two (by decide)).trans h.constants.2.2.1
  have htag := h.tags job (List.mem_cons_self ..)
  unfold entryDispatchAccess entryChildAccess entryLowerAccess
  simp only [hTag0, hTag1, Cond.holds_lt, Cond.holds_eq, hPhase, hPending, hz, ho, ht,
    prep.keep frame (by decide), prep.keep streamNext (by decide)]
  cases job with
  | descend levels mask dst =>
    cases levels with
    | nil => contradiction
    | cons first rest =>
      change first :: rest = row :: tail at hrow
      injection hrow with hfirst htail
      subst first
      subst rest
      by_cases h0 : row 0 = 0
      · simpa only [ite_eq_left h0] using hFrame
      · by_cases h1 : row 0 = 1
        · simpa [EntryGeneratorJob.step, EntryGeneratorJob.frameAt, h0, h1] using hNext
        · simpa [EntryGeneratorJob.step, EntryGeneratorJob.frameAt, h0, h1] using hNext
  | finishChild first rest mask dst =>
    change first :: rest = row :: tail at hrow
    injection hrow with hfirst htail
    subst first
    subst rest
    have h1 : row 0 = 1 := htag
    have h0 : row 0 ≠ 0 := by rw [h1]; decide
    simpa [EntryGeneratorJob.step, EntryGeneratorJob.frameAt, h0, h1] using hStream
  | finishBase first rest mask dst =>
    change first :: rest = row :: tail at hrow
    injection hrow with hfirst htail
    subst first
    subst rest
    have h0 : row 0 ≠ 0 := htag.1
    have h1 : row 0 ≠ 1 := htag.2
    simpa [EntryGeneratorJob.step, EntryGeneratorJob.frameAt, h0, h1] using And.intro hFrame hStream
  | terms first rest mask dst pending selected =>
    change first :: rest = row :: tail at hrow
    injection hrow with hfirst htail
    subst first
    subst rest
    have h0 : row 0 ≠ 0 := htag.1
    have h1 : row 0 ≠ 1 := htag.2
    simp [EntryGeneratorJob.frameAt, h0, h1]
    intro hp
    simpa [EntryGeneratorJob.step, (Nat.ne_of_gt hp)] using hNext
  | finishTerm first rest mask dst pending selected =>
    change first :: rest = row :: tail at hrow
    injection hrow with hfirst htail
    subst first
    subst rest
    have h0 : row 0 ≠ 0 := htag.1
    have h1 : row 0 ≠ 1 := htag.2
    simpa [EntryGeneratorJob.step, EntryGeneratorJob.frameAt, h0, h1] using And.intro hFrame hStream

set_option maxHeartbeats 1200000 in
private theorem generator_step_bounded {W L n : ℕ} {layout : EntryGeneratorLayout} {job jobs emitted x y}
    (hFit : layout.IsValid W) (hLim : EntryGeneratorFrontier L layout)
    (h : EntryGeneratorState W layout (job :: jobs) emitted x)
    (he : Exec W generateEntryStep x y n) : ExecBoundedExact W L generateEntryStep x y n := by
  have ⟨hFrame, _, hStream⟩ := entry_generator_step_frontier hLim h
  have hOne := h.constants.1
  have hSix := h.constants.2.2.2.2
  unfold generateEntryStep at he ⊢
  cases hrow : job.levels with
  | nil =>
    obtain ⟨raw, hp, hpReg, _, _⟩ := read_entry_frame_exec (job.frameAt layout.descriptorEnd)
      hOne (entry_generator_frame_addr_fit hFit h) (entry_generator_head_frame h)
    obtain ⟨m, _, hp⟩ := hp
    apply generator_seq_bounded he (fun hr => generator_read_frame_bounded hr hOne hFrame)
    intro p t k hr hRest
    obtain ⟨rfl, rfl⟩ := hr.unique hp
    have hL : p.regs level = layout.descriptorEnd := by
      have hq : (job.frameAt layout.descriptorEnd).level = layout.descriptorEnd - 6 * job.levels.length := by
        cases job <;> rfl
      change (entryFrameRegs p).level = _
      rw [hpReg, hq, hrow, List.length_nil, Nat.mul_zero, Nat.sub_zero]
    have hEnd : p.regs levelEnd = layout.descriptorEnd :=
      (hp.regs_eq (i := levelEnd) (by decide)).trans h.level_end_eq
    have hFalse : ¬(Cond.lt level levelEnd).Holds p := by
      rw [Cond.holds_lt, hL, hEnd]
      exact Nat.lt_irrefl _
    cases hRest with
    | branch_pos htest _ => exact False.elim (hFalse htest)
    | branch_neg htest hq =>
      refine .branch_neg htest (generator_emit_query_bounded hq (by rwa [hp.regs_eq (i := one) (by decide)]) ?_)
      rw [hp.regs_eq (i := streamNext) (by decide)]
      cases job with
      | descend levels mask dst =>
        have hl : levels = [] := hrow
        subst levels
        exact hStream
      | finishChild => contradiction
      | finishBase => contradiction
      | terms => contradiction
      | finishTerm => contradiction
  | cons row tail =>
    obtain ⟨p, z, hp, hz, prep⟩ := entry_prepare_generation_step hFit h hrow
    have hLevel := entry_generator_new_level h hrow prep
    have hpLevel : p.regs level + 6 ≤ L := by
      rw [← hz.regs_eq (i := level) (by decide), hLevel]
      exact (Nat.sub_le _ _).trans hLim.descriptors
    obtain ⟨t, _, hp⟩ := hp
    obtain ⟨k, _, hz⟩ := hz
    apply generator_seq_bounded he (fun hr => generator_read_frame_bounded hr hOne hFrame)
    intro q t' k' hpref hRest
    obtain ⟨rfl, rfl⟩ := hpref.unique hp
    cases hRest with
    | branch_neg hg _ => exact False.elim (hg prep.guard)
    | branch_pos hg hRest =>
      refine .branch_pos hg ?_
      change Exec W (.seq readEntryLevel entryGeneratorDispatchCode) q y _ at hRest
      apply generator_seq_bounded hRest (fun hr =>
        generator_read_level_bounded hr ((hp.regs_eq (i := one) (by decide)).trans hOne) hpLevel)
      intro a k j hRead hDispatch
      obtain ⟨rfl, rfl⟩ := hRead.unique hz
      exact generator_dispatch_bounded hDispatch ((prep.keep one (by decide)).trans hOne)
        ((prep.keep six (by decide)).trans hSix) (entry_generator_dispatch_access hLim h hrow prep)

private theorem generator_initialize_bounded {W L n : ℕ} {x y : Data 50}
    (h : Exec W initializeEntryGenerator x y n) (hone : x.regs one = 1)
    (hFrame : x.regs frameBase + 6 ≤ L) : ExecBoundedExact W L initializeEntryGenerator x y n := by
  unfold initializeEntryGenerator at h ⊢
  apply generator_seq_bounded h (fun hz => .of_exec_regOnly trivial hz)
  intro a m p ha hp
  apply generator_seq_bounded hp (fun hz => .of_exec_regOnly trivial hz)
  intro b t q hb hq
  obtain ⟨rfl, rfl⟩ := hb.unique Exec.copy
  refine generator_prefix_bounded
    [ram[level ← levelBase], ram[mask ← inputMask], ram[dst ← zero],
      ram[phase ← zero], ram[pending ← zero], ram[selected ← zero]]
    [frame, one] hq (by decide) (by decide) ?_
  intro c k hc hRest
  apply generator_seq_bounded hRest (fun hz => generator_write_frame_bounded hz ?_ ?_)
    (fun _ hz => .of_exec_regOnly trivial hz)
  · rw [hc one (by simp), Data.set_regs_of_ne (by decide : one ≠ frame),
      ha.regs_eq (i := one) (by decide)]
    exact hone
  · rwa [hc frame (by simp), Data.set_regs_self, ha.regs_eq (i := frameBase) (by decide)]

private theorem generator_loop_bounded {W L n : ℕ} {layout : EntryGeneratorLayout} {jobs emitted x y}
    (hFit : layout.IsValid W) (hLim : EntryGeneratorFrontier L layout)
    (h : EntryGeneratorState W layout jobs emitted x)
    (he : Exec W (.loop (.lt zero running) generateEntryStep) x y n) :
    ExecBoundedExact W L (.loop (.lt zero running) generateEntryStep) x y n := by
  induction n using Nat.strong_induction_on generalizing x jobs emitted with
  | _ n ih =>
    cases he with
    | loop_exit hg => exact .loop_exit hg
    | loop_iter hg hStep hLoop =>
      cases jobs with
      | nil =>
        rw [Cond.holds_lt, h.constants.2.1, h.running_eq] at hg
        exact False.elim (Nat.not_lt_zero _ hg)
      | cons job jobs =>
        obtain ⟨z, hz, hEffect⟩ := entry_generator_step_effect hFit h
        obtain ⟨k, _, hz⟩ := hz
        obtain ⟨rfl, _⟩ := hStep.unique hz
        obtain ⟨hNext, _⟩ := entry_generator_effect_state hFit h hEffect
        exact .loop_iter hg (generator_step_bounded hFit hLim h hStep)
          (ih _ (by omega) hNext hLoop)

private theorem generator_from_levels_bounded {W L n : ℕ} {layout : EntryGeneratorLayout} {x y : Data 50}
    (hFit : layout.IsValid W) (hLim : EntryGeneratorFrontier L layout)
    (ht : x.regs top = layout.top) (hl : x.regs levelBase = layout.descriptorBase)
    (he : x.regs levelEnd = layout.descriptorEnd)
    (hf : x.regs frameBase = layout.frameBase) (hs : x.regs streamBase = layout.streamBase)
    (hC : EntryLevelConstants x) (hd : entryRecordsAt x layout.descriptorBase layout.descriptors)
    (hReady : entryGeneratorReady W layout.top layout.descriptors (x.regs inputMask))
    (hSpace : 8 * (entryWordsFromLevels layout.descriptors (x.regs inputMask) 0).length ≤ layout.streamWords)
    (h : Exec W entryGeneratorFromLevelsCode x y n) : ExecBoundedExact W L entryGeneratorFromLevelsCode x y n := by
  have hFrame := hLim.frames
  rw [EntryGeneratorLayout.frameWords] at hFrame
  have hInitFrame : x.regs frameBase + 6 ≤ L := by rw [hf]; omega
  obtain ⟨z, hz, hState, _⟩ := entry_generator_initialize_exec hFit ht hl he hf hs hC hd hReady hSpace
  obtain ⟨m, _, hz⟩ := hz
  apply generator_seq_bounded h (fun hh => generator_initialize_bounded hh hC.hOne hInitFrame)
  intro a k p ha hp
  obtain ⟨rfl, _⟩ := ha.unique hz
  exact generator_loop_bounded hFit hLim hState hp

private theorem generator_constants_bounded {W L n : ℕ} {x y : Data 50}
    (consts : List (Fin 50 × ℕ)) {rest : Code Basis.standard 50}
    (h : Exec W (generatorRegPrefix (consts.map fun c => .op (.const c.1 c.2)) rest) x y n)
    (hRest : ∀ {m}, Exec W rest (consts.foldl (fun a c => a.set c.1 c.2) x) y m →
      ExecBoundedExact W L rest (consts.foldl (fun a c => a.set c.1 c.2) x) y m) :
    ExecBoundedExact W L (generatorRegPrefix (consts.map fun c => .op (.const c.1 c.2)) rest) x y n := by
  induction consts generalizing x n with
  | nil => exact hRest h
  | cons c cs ih =>
    change Exec W (.seq (.op (.const c.1 c.2))
      (generatorRegPrefix (cs.map fun c => .op (.const c.1 c.2)) rest)) x y n at h
    apply generator_seq_bounded h (fun hz => .of_exec_regOnly trivial hz)
    intro z m p hz hp
    have hz' : z = x.set c.1 c.2 := by
      cases hz with
      | op hEval =>
        rw [Op.eval_const, Data.put_eq_some] at hEval
        exact hEval.2.symm
    subst z
    exact ih hp hRest

set_option maxHeartbeats 1800000 in
/-- Generate the exact entry stream while keeping all memory accesses below the exclusive frontier. -/
theorem entry_generator_code_execBounded {W L j jStar tree modBase dest frameAddr streamAddr streamSpace : ℕ}
    {labels : TruncationLabels j jStar} (x : Data 50) (construction : TruncationConstruction labels)
    (hvalid : construction.Valid) (η : Fin labels.count) (ν : Fin (truncationBlocks j jStar))
    (u : Finset (Fin (lagrangeWidth jStar)))
    (hb : x.regs bottom = jStar) (ht : x.regs top = jStar + (j - jStar)) (ho : x.regs ordinal = ν.val)
    (hm : x.regs inputMask = entryMask u)
    (hTree : x.regs treeBase = tree) (hMod : x.regs modulusBase = modBase)
    (hLevel : x.regs levelBase = dest) (hFrame : x.regs frameBase = frameAddr) (hStream : x.regs streamBase = streamAddr)
    (hnum : EntryLevelsFit W (jStar + (j - jStar)))
    (hWidth : lagrangeWidth (jStar + (j - jStar)) < W)
    (hpath : Block.HoldsList tree (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords x.mem)
    (hmod : EntryModuliAt modBase (jStar + (j - jStar)) x.mem)
    (hvalues : ∀ v ∈ (decodedPathOfTrace (j - jStar) (construction.label η).val).workspaceWords, Fits W v)
    (htf : Fits W (tree + nodeWorkspaceWords jStar (j - jStar)))
    (hmf : Fits W (modBase + jStar + (j - jStar)))
    (hdf : Fits W (dest + 6 * entryLevelCount jStar (j - jStar)))
    (hff : Fits W (frameAddr + 6 * (entryLevelCount jStar (j - jStar) + 1)))
    (hsf : Fits W (streamAddr + streamSpace))
    (hsepT : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) tree (nodeWorkspaceWords jStar (j - jStar)))
    (hsepM : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) modBase (jStar + (j - jStar) + 1))
    (hsepDF : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)))
    (hsepDS : DisjointWords dest (6 * entryLevelCount jStar (j - jStar)) streamAddr streamSpace)
    (hsepFS : DisjointWords frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)) streamAddr streamSpace)
    (hTreeBound : tree + nodeWorkspaceWords jStar (j - jStar) ≤ L)
    (hModBound : modBase + jStar + (j - jStar) + 1 ≤ L)
    (hDescBound : dest + 6 * entryLevelCount jStar (j - jStar) ≤ L)
    (hFrameBound : frameAddr + 6 * (entryLevelCount jStar (j - jStar) + 1) ≤ L)
    (hStreamBound : streamAddr + streamSpace ≤ L)
    (hSpace : 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ≤ streamSpace) :
    ∃ y, ExecBounded W L entryGeneratorCode x y (entryGeneratorCost jStar (j - jStar)) ∧
      y.regs streamNext = streamAddr + 8 * (entryStream (pathEntryPlan construction η ν u) 0).length ∧
      EntryStreamAt y streamAddr (entryStream (pathEntryPlan construction η ν u) 0) ∧
      (∀ p, OutsideWords dest (6 * entryLevelCount jStar (j - jStar)) p →
        OutsideWords frameAddr (6 * (entryLevelCount jStar (j - jStar) + 1)) p →
        OutsideWords streamAddr streamSpace p → y.mem p = x.mem p) := by
  obtain ⟨y, ⟨n, hn, hExec⟩, hyEnd, hyWords, hyFrame⟩ :=
    entry_generator_code_exec x construction hvalid η ν u hb ht ho hm hTree hMod hLevel hFrame hStream hnum hWidth
      hpath hmod hvalues htf hmf hdf hff hsf hsepT hsepM hsepDF hsepDS hsepFS hSpace
  refine ⟨y, ⟨n, hn, ?_⟩, hyEnd, hyWords, hyFrame⟩
  let depth := j - jStar
  let topStage := jStar + depth
  let trace := (construction.label η).val
  let child : Fin (2 ^ depth) := ν
  let path := decodedPathOfTrace depth trace
  let rows := entryBranchLevels jStar depth path child
  let stream := entryStream (pathEntryPlan construction η ν u) 0
  let layout : EntryGeneratorLayout := ⟨topStage, rows.map EntryLevel.record, dest, frameAddr, streamAddr, streamSpace⟩
  have hshape := entry_path_shape_of_trace depth trace
  have hlen : layout.descriptors.length = entryLevelCount jStar depth := by
    change (rows.map EntryLevel.record).length = _
    rw [List.length_map]
    exact entry_branch_levels_length hshape child
  have hWidth' : topStage + 1 < W := by
    have hl : topStage + 1 < 2 ^ (topStage + 1) := Nat.lt_two_pow_self
    change 2 ^ (topStage + 1) - 1 < W at hWidth
    omega
  have hDegree : Fits W (stageFieldDegree topStage) := hnum.scalar.of_le (by
    change 4 * (topStage + 1) ≤ 12 * (topStage + 1) ^ 2 + 32
    nlinarith [Nat.zero_le topStage])
  have hSlots : Fits W (2 * layout.descriptors.length + 2) := by
    rw [hlen, entry_level_count_eq]
    have hp := loweringCount_le jStar depth
    have hh := Nat.div_le_self (topStage ^ 2) 2
    have hd : depth ≤ topStage := Nat.le_add_left _ _
    apply hnum.scalar.of_le
    change 2 * (depth + loweringCount jStar depth) + 2 ≤ 12 * (topStage + 1) ^ 2 + 32
    change loweringCount jStar depth ≤ topStage ^ 2 / 2 at hp
    nlinarith
  have hFit : layout.IsValid W := by
    refine ⟨hWidth, hWidth', hSlots, ?_, ?_, hsf, ?_, ?_, ?_⟩
    · unfold EntryGeneratorLayout.descriptorEnd
      rw [hlen]
      exact hdf
    · unfold EntryGeneratorLayout.frameWords
      rw [hlen]
      exact hff
    · unfold EntryGeneratorLayout.frameWords
      rw [hlen]
      exact hsepDF
    · rw [hlen]
      exact hsepDS
    · unfold EntryGeneratorLayout.frameWords
      rw [hlen]
      exact hsepFS
  have hFrontier : EntryGeneratorFrontier L layout := by
    refine ⟨?_, ?_, hStreamBound⟩
    · unfold EntryGeneratorLayout.descriptorEnd
      rw [hlen]
      exact hDescBound
    · unfold EntryGeneratorLayout.frameWords
      rw [hlen]
      exact hFrameBound
  let consts : List (Fin 50 × ℕ) := [(zero, 0), (one, 1), (two, 2), (four, 4), (five, 5), (six, 6), (seven, 7)]
  apply generator_constants_bounded consts hExec
  intro m hmTail
  let a := consts.foldl (fun a c => a.set c.1 c.2) x
  have haKeep (i : Fin 50) (hi : i.val < 9) : a.regs i = x.regs i := by
    change (((((((x.set zero 0).set one 1).set two 2).set four 4).set five 5).set six 6).set seven 7).regs i =
      x.regs i
    repeat' rw [Data.set_regs_of_ne]
    all_goals
      intro e
      have hv := congrArg Fin.val e
      norm_num [one, zero, two, four, five, six, seven] at hv
      omega
  have haMem : a.mem = x.mem := rfl
  have haConst : EntryLevelConstants a := by constructor <;> rfl
  obtain ⟨b, ⟨k, _, hbExact⟩, hbEnd, _, hbData, _, hbKeep⟩ := entry_levels_code_execBounded a path child hshape hnum haConst
    ((haKeep _ (by decide)).trans hb) ((haKeep _ (by decide)).trans ht) ((haKeep _ (by decide)).trans ho)
    ((haKeep _ (by decide)).trans hTree) ((haKeep _ (by decide)).trans hMod) ((haKeep _ (by decide)).trans hLevel)
    (haMem.symm ▸ hpath) (haMem.symm ▸ hmod) hvalues htf hmf hdf hTreeBound hModBound hDescBound hsepT hsepM
  have hKeep (i : Fin 50) (hi : i.val < 9) : b.regs i = x.regs i :=
    (hbKeep i (Or.inl (by omega))).trans (haKeep i hi)
  have hc : EntryLevelConstants b := ⟨(hbKeep _ (by decide)).trans haConst.hOne,
    (hbKeep _ (by decide)).trans haConst.hZero, (hbKeep _ (by decide)).trans haConst.hTwo,
    (hbKeep _ (by decide)).trans haConst.hFour, (hbKeep _ (by decide)).trans haConst.hFive,
    (hbKeep _ (by decide)).trans haConst.hSix, (hbKeep _ (by decide)).trans haConst.hSeven⟩
  have hbMask := (hKeep inputMask (by decide)).trans hm
  have hd : entryRecordsAt b layout.descriptorBase layout.descriptors := entry_level_records_of_words rows hbData
  have hready : entryGeneratorReady W topStage layout.descriptors (b.regs inputMask) := by
    rw [hbMask, entry_mask_eq_finset_position_mask]
    exact entryGeneratorReadyFor_of_trace (fun word i hi => ((descending_entry_bits_spec word).2 i).mp hi)
      trace child u hWidth hDegree
  have hWords : entryWordsFromLevels layout.descriptors (b.regs inputMask) 0 = stream.map EntryInstruction.words := by
    rw [hbMask]
    exact entry_words_path_entry_plan construction hvalid η ν u 0
  apply generator_seq_bounded hmTail
  · intro c p hc'
    obtain ⟨rfl, rfl⟩ := hc'.unique hbExact.toExec
    exact hbExact
  · intro c p q hc' hrun
    obtain ⟨rfl, _⟩ := hc'.unique hbExact.toExec
    exact generator_from_levels_bounded hFit hFrontier ((hKeep _ (by decide)).trans ht)
      ((hKeep _ (by decide)).trans hLevel) (by unfold EntryGeneratorLayout.descriptorEnd; rwa [hlen])
      ((hKeep _ (by decide)).trans hFrame) ((hKeep _ (by decide)).trans hStream)
      hc hd hready (by rw [hWords, List.length_map]; exact hSpace) hrun

set_option maxHeartbeats 1000000 in
/-- The generator preserves its nine input registers. -/
theorem entry_generator_code_preserves_input :
    ∀ i : Fin 50, i.val < 9 → entryGeneratorCode.Preserves i := by decide

end DesignPIR.Lib.SummariesAlt
