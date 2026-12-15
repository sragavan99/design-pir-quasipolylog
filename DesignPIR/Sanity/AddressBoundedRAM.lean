import DesignPIR.Defs.AddressBoundedRAM
import DesignPIR.Sanity.WordRAM

/-! # Checks of the word-length and address quantifiers -/

namespace DesignPIR.WordRAM.Sanity

open Cslib.WordRAM

private theorem two_fits {W : ℕ} (hW : 2 ≤ W) : Fits W 2 :=
  lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right two_pos hW)

private theorem two_input_fits {W : ℕ} (hW : 2 ≤ W) : InputFits W [2] := by
  refine ⟨(two_fits hW).of_le (by decide), ?_⟩
  intro a ha
  simp only [List.mem_singleton] at ha
  exact ha ▸ two_fits hW

/-- The program that halts at once never leaves its initial state. -/
private theorem haltProg_runs_init {W m : ℕ} {input : List ℕ} {t : State 1}
    (hr : Runs W haltProg (.init input) t m) : t = .init input := by
  induction hr with
  | refl => rfl
  | tail s t m _ hStep ih =>
    subst ih
    simp [Next, step, haltProg, State.init] at hStep

/-- It returns its input at address `0`, so the returned list occupies addresses up to the
input length. -/
theorem haltProg_returnsBelow (W : ℕ) (input : List ℕ) :
    ReturnsBelow W haltProg input (input.length + 1) := by
  intro t m v hr hh
  obtain rfl := haltProg_runs_init hr
  have hv : v = 0 := by
    simp [step, haltProg, State.init] at hh
    simpa [Data.init] using hh.symm
  subst v
  change 0 + (outputList (Data.init input : Data 1).mem 0).length < _
  rw [outputList_init]
  omega

/-- A program can return its input within one step for all admitted widths. The returned
list `[2]` occupies addresses `0` and `1`, so the address bound is `2`. -/
theorem halt_address_bounded :
    RunsWithinAddressBound haltProg 2 2 (fun _ (_ : Unit) => [2]) (fun _ _ => [2]) 1 := by
  intro W hW
  have h2 : 2 ≤ W := by
    by_contra! hw
    have hp : 2 ^ W ≤ (2 : ℕ) ^ 1 := Nat.pow_le_pow_right two_pos (show W ≤ 1 by omega)
    omega
  refine ⟨fun _ => two_input_fits h2, ?_, fun _ => ⟨?_, haltProg_returnsBelow W [2]⟩⟩
  · intro _ w hw _
    subst w
    refine ⟨1, ⟨.init [2], 0, 0, Relation.RelatesInSteps.refl _, rfl, outputList_init _, ?_, rfl⟩,
      le_rfl⟩
    simpa only [Nat.zero_add] using (two_input_fits h2).1
  · intro t m hr
    obtain ⟨hl, hs⟩ := haltProg_addressesBelow W [2] t m hr
    exact ⟨fun d a h => (hl d a h).trans (by decide), fun a v h => (hs a v h).trans (by decide)⟩

/-- The returned list counts toward the address bound: a bound of `1` admits the header of
the returned list `[2]` at address `0` but not its entry at address `1`. -/
example (T : ℕ) :
    ¬ RunsWithinAddressBound haltProg 2 1 (fun _ (_ : Unit) => [2]) (fun _ _ => [2]) T := by
  intro h
  have hret := ((h 2 (by decide)).2.2 ()).2 (.init [2]) 0 0 (Relation.RelatesInSteps.refl _)
    (by simp [step, haltProg, State.init, Data.init])
  change 0 + (outputList (Data.init [2] : Data 1).mem 0).length < 1 at hret
  rw [outputList_init] at hret
  simp at hret

/-- Read one address equal to the word length, then return the input at address zero. -/
def loadWidthProgram : Program Basis.standard 2 :=
  [.op (.width 0), .op (.load 1 0), .op (.const 0 0), .halt 0]

private theorem load_width_reaches_load (W : ℕ) (input : List ℕ) :
    Runs W loadWidthProgram (.init input) ⟨1, (Data.init input).set 0 W⟩ 1 :=
  .single (step_op (p := loadWidthProgram) (s := .init input) (o := .width 0) rfl (Op.eval_width ..))

private theorem load_width_executes (W : ℕ) (input : List ℕ) (hfit : InputFits W input) :
    ExecutesList W loadWidthProgram (.init input) input 4 := by
  let d₀ : Data 2 := .init input
  let d₁ := d₀.set 0 W
  let d₂ := d₁.set 1 (d₁.mem (d₁.regs 0))
  let d₃ := d₂.set 0 0
  refine ⟨⟨3, d₃⟩, 3, 0, ?_, ?_, outputList_init (r := 2) input, ?_, rfl⟩
  · refine .head _ ⟨1, d₁⟩ _ _ ?_ (.head _ ⟨2, d₂⟩ _ _ ?_ (.single ?_))
    · exact step_op (p := loadWidthProgram) (s := .init input) (o := .width 0) rfl (Op.eval_width ..)
    · exact step_op (p := loadWidthProgram) (s := ⟨1, d₁⟩) (o := .load 1 0) rfl rfl
    · exact step_op (p := loadWidthProgram) (s := ⟨2, d₂⟩) (o := .const 0 0) rfl
        (Data.put_of_fits (Nat.two_pow_pos W))
  · rfl
  · simpa only [Nat.zero_add] using hfit.1

/-- The load at address `W` satisfies the old running-time predicate on input `[2]`. -/
theorem load_width_runs_within :
    RunsWithin loadWidthProgram 1 2 (fun _ (_ : Unit) => [2]) (fun _ _ => [2]) 4 := by
  refine runsWithin_iff.2 fun _ W hW => ?_
  have hw : 2 ≤ W := hW
  exact ⟨two_input_fits hw, 4, load_width_executes W [2] (two_input_fits hw), le_rfl⟩

/-- For every size and proposed address bound there is an admitted word length at which
the program loads at an address at least as large as that bound. -/
theorem load_width_violates_address_bound (n B : ℕ) (input : List ℕ) :
    ∃ W : ℕ, n + B ≤ 2 ^ W ∧ ¬ AddressesBelow W loadWidthProgram input B := by
  let W := n + B
  refine ⟨W, W.lt_two_pow_self.le, fun h => ?_⟩
  have hload := (h _ 1 (load_width_reaches_load W input)).1 1 0 rfl
  have hw : W < B := by simpa [Data.set] using hload
  omega

/-- The unbounded load excludes the old witness for every address and time budget. -/
theorem load_width_not_address_bounded (B T : ℕ) :
    ¬ RunsWithinAddressBound loadWidthProgram 2 B (fun _ (_ : Unit) => [2]) (fun _ _ => [2]) T := by
  obtain ⟨W, hW, haddr⟩ := load_width_violates_address_bound 2 B [2]
  exact fun h => haddr ((h W hW).2.2 ()).1

/-- The same control with an empty input and output. -/
theorem load_width_empty_control (n B T : ℕ) :
    RunsWithin loadWidthProgram 1 n (fun _ (_ : Unit) => []) (fun _ _ => []) 4 ∧
      ¬ RunsWithinAddressBound loadWidthProgram n B (fun _ (_ : Unit) => []) (fun _ _ => []) T := by
  constructor
  · refine runsWithin_iff.2 fun _ W _ => ?_
    have hfit : InputFits W [] := by simp [InputFits, Fits]
    exact ⟨hfit, 4, load_width_executes W [] hfit, le_rfl⟩
  · obtain ⟨W, hW, haddr⟩ := load_width_violates_address_bound n B []
    exact fun h => haddr ((h W hW).2.2 ()).1

/-- Read the word length into register `0` and return it as an address. The program uses no
load or store, and the list it returns is the empty list at address `W`. -/
def haltWidthProgram : Program Basis.standard 1 := [.op (.width 0), .halt 0]

private theorem haltWidth_runs (W : ℕ) :
    Runs W haltWidthProgram (.init []) ⟨1, (Data.init [] : Data 1).set 0 W⟩ 1 :=
  .single (step_op (p := haltWidthProgram) (s := .init []) (o := .width 0) rfl (Op.eval_width ..))

private theorem haltWidth_halts (W : ℕ) :
    step W haltWidthProgram ⟨1, (Data.init [] : Data 1).set 0 W⟩ = .halt W := by
  simp [step, haltWidthProgram, Data.set]

/-- Apart from the returned address, the program meets every clause of
`RunsWithinAddressBound` at every word length with any address bound: the input fits, it
returns the empty list within two steps, and it executes no load or store. -/
theorem haltWidth_meets_other_clauses (B W : ℕ) :
    InputFits W [] ∧
      haltWidthProgram.ComputesListInTime (fun _ (_ : Unit) => []) (fun _ _ => 2)
        (fun _ w => w = W) (fun _ => []) ∧
      AddressesBelow W haltWidthProgram [] B := by
  have hfit : InputFits W [] := by simp [InputFits, Fits]
  refine ⟨hfit, ?_, ?_⟩
  · intro _ w hw _
    cases hw
    refine ⟨2, ⟨_, 1, W, haltWidth_runs W, haltWidth_halts W, ?_, ?_, rfl⟩, le_rfl⟩
    · refine outputList_eq_iff.2 ⟨?_, fun i => i.elim0⟩
      simp [Data.set, Data.init]
    · simpa using fits_self W
  · intro t m _
    refine ⟨fun d a h => ?_, fun a v h => ?_⟩ <;>
    · rcases t with ⟨pc, _⟩
      rcases pc with _ | _ | pc <;> simp [haltWidthProgram, Op.width] at h

/-- The returned address `W` exceeds every proposed bound at an admitted width, so the
program does not run within any address bound. -/
theorem haltWidth_not_address_bounded (n B T : ℕ) :
    ¬ RunsWithinAddressBound haltWidthProgram n B (fun _ (_ : Unit) => []) (fun _ _ => []) T := by
  intro h
  have hret := ((h (n + B) (n + B).lt_two_pow_self.le).2.2 ()).2 _ 1 (n + B)
    (haltWidth_runs (n + B)) (haltWidth_halts (n + B))
  omega

/-- A store at address `5` fails a bound of `5` at an admitted width. -/
example (T : ℕ) :
    ¬ RunsWithinAddressBound r2cStoreProg 2 5 (fun _ (_ : Unit) => []) (fun _ _ => []) T := by
  intro h
  exact r2c_not_storeProg_addressesBelow (W := 3) le_rfl [] ((h 3 (by decide)).2.2 ()).1

/-- At every admitted width, the input length itself must fit in a word. -/
example (B T : ℕ) :
    ¬ RunsWithinAddressBound haltProg 2 B (fun W (_ : Unit) => List.replicate (2 ^ W) 0)
      (fun _ _ => []) T := by
  intro h
  let W := 2 + B
  have hfit := ((h W W.lt_two_pow_self.le).1 ()).1
  simp [Fits] at hfit

/-! ## Positive instances for the roles -/

/-- Put a length header immediately before the desired segment and return its address. -/
private def segmentProgram (address size : ℕ) : Program Basis.standard 2 :=
  [.op (.const 0 address), .op (.const 1 size), .op (.store 0 1), .halt 0]

private def segmentResult (address size : ℕ) (input : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin size => input.getD (address + i.val) 0

private theorem segment_executes {W address size : ℕ} (input : List ℕ)
    (hf : Fits W (address + size)) :
    ExecutesList W (segmentProgram address size) (.init input) (segmentResult address size input) 4 := by
  let d₀ : Data 2 := .init input
  let d₁ := d₀.set 0 address
  let d₂ := d₁.set 1 size
  let d₃ := d₂.write address size
  refine ⟨⟨3, d₃⟩, 3, address, ?_, rfl, ?_, ?_, rfl⟩
  · refine .head _ ⟨1, d₁⟩ _ _ ?_ (.head _ ⟨2, d₂⟩ _ _ ?_ (.single ?_))
    · exact step_op rfl (Data.put_of_fits (hf.of_le (Nat.le_add_right _ _)))
    · exact step_op rfl (Data.put_of_fits (hf.of_le (Nat.le_add_left _ _)))
    · exact step_op (o := .store 0 1) rfl rfl
  · refine outputList_eq_iff.2 ⟨by simp [d₃, Data.write, segmentResult], fun i => ?_⟩
    change d₃.mem (address + 1 + i.val) = (segmentResult address size input)[i.val]
    rw [show address + 1 + i.val = address + i.val + 1 by omega]
    simp [segmentResult, d₃, d₂, d₁, d₀, Data.write, Function.update,
      show address + i.val + 1 ≠ address by omega, Data.init_mem_succ]
  · simpa [segmentResult] using hf

private theorem segment_store_address {W address size : ℕ} {input : List ℕ} {t : State 2}
    {m : ℕ} (hr : Runs W (segmentProgram address size) (.init input) t m)
    (ha : Fits W address) (hs : Fits W size) :
    (t.pc = 1 → t.data.regs 0 = address) ∧
      (t.pc = 2 → t.data.regs 0 = address ∧ t.data.regs 1 = size) ∧
      (t.pc = 3 → t.data.regs 0 = address ∧ t.data.mem address = size) := by
  induction hr with
  | refl => simp [State.init]
  | tail s t m _ hStep ih =>
    rcases s with ⟨pc, data⟩
    simp only [Next] at hStep
    rcases pc with _ | _ | _ | _ | pc
    · simp [step, segmentProgram, Data.put, ha] at hStep
      subst hStep
      simp
    · simp [step, segmentProgram, Data.put, hs] at hStep
      subst hStep
      simpa using ih.1 rfl
    · simp [step, segmentProgram] at hStep
      subst hStep
      obtain ⟨h0, h1⟩ := ih.2.1 rfl
      simp only at h0 h1
      simp [Data.write, h0, h1]
    · simp [step, segmentProgram] at hStep
    · simp [step, segmentProgram] at hStep

private theorem segment_addresses_below {W address size B : ℕ} (input : List ℕ)
    (h : address < B) (hf : Fits W (address + size)) :
    AddressesBelow W (segmentProgram address size) input B := by
  intro t m hr
  have haddr := fun h => ((segment_store_address hr (hf.of_le (Nat.le_add_right _ _))
    (hf.of_le (Nat.le_add_left _ _))).2.1 h).1
  rcases t with ⟨pc, data⟩
  refine ⟨fun d a hi => ?_, fun a v hi => ?_⟩
  · rcases pc with _ | _ | _ | _ | pc <;> simp [segmentProgram] at hi
  · rcases pc with _ | _ | _ | _ | pc <;> simp [segmentProgram] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact (haddr rfl).trans_lt h

private theorem step_ne_halt_of_op {W pc : ℕ} {data : Data 2} {p : Program Basis.standard 2}
    {o : Op Basis.standard 2} (hp : p[pc]? = some (.op o)) (v : ℕ) :
    step W p ⟨pc, data⟩ ≠ .halt v := by
  simp only [step, hp]
  split <;> simp

/-- The returned segment, with its header at `address`, lies below `B`. -/
private theorem segment_returns_below {W address size B : ℕ} (input : List ℕ)
    (h : address + size < B) (hf : Fits W (address + size)) :
    ReturnsBelow W (segmentProgram address size) input B := by
  intro t m v hr hh
  have hinv := segment_store_address hr (hf.of_le (Nat.le_add_right _ _))
    (hf.of_le (Nat.le_add_left _ _))
  rcases t with ⟨pc, data⟩
  rcases pc with _ | _ | _ | _ | pc
  · exact absurd hh (step_ne_halt_of_op rfl v)
  · exact absurd hh (step_ne_halt_of_op rfl v)
  · exact absurd hh (step_ne_halt_of_op rfl v)
  swap
  · simp [step, segmentProgram] at hh
  simp [step, segmentProgram] at hh
  obtain ⟨h0, hm⟩ := hinv.2.2 rfl
  subst hh
  simp only [length_outputList]
  rw [h0, hm]
  exact h

private theorem segment_within {α : Type} {address size : ℕ} {enc f : ℕ → α → List ℕ}
    (hs : address + size < 7) (ha : address < 7)
    (hfit : ∀ W a, 3 ≤ W → InputFits W (enc W a))
    (hout : ∀ W a, 3 ≤ W → segmentResult address size (enc W a) = f W a) :
    RunsWithinAddressBound (segmentProgram address size) 1 7 enc f 4 := by
  intro W hW
  have h3 : 3 ≤ W := by
    by_contra! h
    have hp : 2 ^ W ≤ (2 : ℕ) ^ 2 := Nat.pow_le_pow_right two_pos (show W ≤ 2 by omega)
    omega
  have hf : Fits W (address + size) := lt_of_le_of_lt hs.le (lt_of_lt_of_le
    (by decide : 7 < 2 ^ 3) (Nat.pow_le_pow_right two_pos h3))
  refine ⟨fun a => hfit W a h3, ?_, fun a =>
    ⟨segment_addresses_below (enc W a) ha hf, segment_returns_below (enc W a) hs hf⟩⟩
  intro a v hv _
  subst v
  rw [← hout W a h3]
  exact ⟨4, segment_executes (enc W a) hf, le_rfl⟩

/-- Both servers store and return a single database bit. -/
private def oneRecordScheme : CommonPreprocessedPIRScheme 1 2 where
  slen := 1
  dlen := 1
  qlen _ := 0
  alen _ := 1
  prep x := x
  query _ _ _ := 0
  answer _ x _ := x
  reconstruct _ _ x := x 0 0

example : oneRecordScheme.toPIRScheme.Correct (pirTask 1) := by
  intro db i _
  fin_cases i
  rfl

example : oneRecordScheme.toPIRScheme.TPrivate 1 := fun _ _ _ _ _ => rfl

private theorem pack_single_bit {W : ℕ} (hW : 1 ≤ W) (x : Bits 1) :
    pack W x = [(x 0).val] := by
  have hx : (![x 0] : Bits 1) = x := by
    funext i
    fin_cases i
    rfl
  have hp := r2c_pack_one hW (x 0)
  rwa [hx] at hp

private theorem oneRecord_queryInput {W : ℕ} (hW : 3 ≤ W) (a : Fin 1 × Bits 1) :
    queryInput oneRecordScheme.toPreprocessedPIRScheme W a = [1, 0, (a.2 0).val] := by
  simp [queryInput, oneRecordScheme, CommonPreprocessedPIRScheme.toPreprocessedPIRScheme,
    pack_single_bit (by omega : 1 ≤ W)]

example : ClientQueryWithinAddressBound (segmentProgram 0 0) oneRecordScheme 7 4 := by
  apply segment_within (by decide) (by decide)
  · intro W a hW
    change Fin 1 × Bits 1 at a
    rw [oneRecord_queryInput hW a]
    have hw : 8 ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
    have ha := ZMod.val_lt (a.2 0)
    simp [InputFits, Fits]
    omega
  · intro W a hW
    simp [segmentResult, packAll, oneRecordScheme, List.flatMap_eq_nil_iff,
      pack_bits_zero (by omega : 1 ≤ W)]

private theorem oneRecord_serverInput {W : ℕ} (hW : 3 ≤ W) (b : Fin 2)
    (a : Bits 1 × Bits 0) :
    serverInput oneRecordScheme.toPreprocessedPIRScheme b W a = [1, b.val, (a.1 0).val] := by
  simp [serverInput, oneRecordScheme, CommonPreprocessedPIRScheme.toPreprocessedPIRScheme,
    pack_bits_zero (by omega : 1 ≤ W), pack_single_bit (by omega : 1 ≤ W)]

private theorem oneRecord_server :
    ServerWithinAddressBound (segmentProgram 2 1) oneRecordScheme 7 4 := by
  intro b
  apply segment_within (by decide) (by decide)
  · intro W a hW
    rw [oneRecord_serverInput hW b a]
    have hw : 8 ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
    have ha := ZMod.val_lt (a.1 0)
    simp [InputFits, Fits]
    omega
  · intro W a hW
    rw [oneRecord_serverInput hW b a]
    simp [segmentResult, List.ofFn_succ, oneRecordScheme, pack_single_bit (by omega : 1 ≤ W)]

example : ServerFromDBWithinAddressBound (segmentProgram 2 1) oneRecordScheme 7 4 :=
  oneRecord_server

example : PrepWithinAddressBound (segmentProgram 1 1) oneRecordScheme 7 4 := by
  apply segment_within (by decide) (by decide)
  · intro W a hW
    rw [pack_single_bit (by omega : 1 ≤ W)]
    have hw : 8 ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
    have ha := ZMod.val_lt (a 0)
    simp [InputFits, Fits]
    omega
  · intro W a hW
    simp [segmentResult, List.ofFn_succ, oneRecordScheme, pack_single_bit (by omega : 1 ≤ W)]

private theorem oneRecord_reconstructInput {W : ℕ} (hW : 3 ≤ W)
    (a : Fin 1 × Bits 1 × (Fin 2 → Bits 1)) :
    reconstructInput oneRecordScheme.toPreprocessedPIRScheme W a =
      [1, 0, (a.2.1 0).val, (a.2.2 0 0).val, (a.2.2 1 0).val] := by
  simp [reconstructInput, oneRecordScheme, CommonPreprocessedPIRScheme.toPreprocessedPIRScheme,
    pack_single_bit (by omega : 1 ≤ W), packAll, List.finRange_succ]

example : ClientReconstructWithinAddressBound (segmentProgram 3 1) oneRecordScheme 7 4 := by
  apply segment_within (by decide) (by decide)
  · intro W a hW
    change Fin 1 × Bits 1 × (Fin 2 → Bits 1) at a
    rw [oneRecord_reconstructInput hW a]
    have hw : 8 ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
    have ha := ZMod.val_lt (a.2.1 0)
    have h0 := ZMod.val_lt (a.2.2 0 0)
    have h1 := ZMod.val_lt (a.2.2 1 0)
    simp [InputFits, Fits]
    omega
  · intro W a hW
    rw [oneRecord_reconstructInput hW a]
    simp [segmentResult, List.ofFn_succ, oneRecordScheme]

/-- A seed of length one followed by the zero message and storage lengths. -/
private def lengthsExampleScheme : CommonPreprocessedPIRScheme 1 2 where
  slen := 1
  qlen _ := 0
  alen _ := 0
  dlen := 0
  prep _ := 0
  query _ _ _ := 0
  answer _ _ _ := 0
  reconstruct _ _ _ := 0

private theorem lengths_input_fits {W : ℕ} (hW : 3 ≤ W) : InputFits W [1] := by
  have h8 : 8 ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
  have h : 1 < 2 ^ W := by omega
  simp [InputFits, Fits, h]

example : LengthsWithinAddressBound (segmentProgram 0 6) lengthsExampleScheme 7 4 := by
  apply segment_within (by decide) (by decide)
  · exact fun _ _ hW => lengths_input_fits hW
  · exact fun _ _ _ => rfl

example : ClientLengthsWithinAddressBound (segmentProgram 0 5) lengthsExampleScheme 7 4 := by
  apply segment_within (by decide) (by decide)
  · exact fun _ _ hW => lengths_input_fits hW
  · exact fun _ _ _ => rfl

end DesignPIR.WordRAM.Sanity
