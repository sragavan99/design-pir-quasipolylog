import DesignPIR.Defs.WordRAM

/-!
# Sanity checks for `Defs/WordRAM.lean`

* `pack` on a small string, at two word lengths.
* A positive check: the one-instruction program `halt` returns its input, so it computes the
  identity within one step, and it uses no address.
* Negative controls: no program runs within `0` steps (the final `halt` is counted), no
  program runs within any bound on an input too long to fit, a server cannot answer within `0`
  steps, and a program that loads address `0` does not use only addresses below `0`.
* The lengths programs: word-RAM runs are deterministic, so one lengths program fixes every
  length of a scheme (the seed's, and each server's query, answer and stored lengths), and one
  client-lengths program fixes the seed, query and answer lengths; the order of both lists;
  positive instances, one with no servers and one with two servers whose lengths all differ;
  and neither kind of program runs within `0` steps.
-/

namespace DesignPIR

namespace WordRAM.Sanity

open Cslib.WordRAM

/-- `RunsWithin` unfolded from cslib-frontier's `Program.ComputesListInTime`: at every admitted
word length, every input fits, and the program returns the required list within the bound. -/
theorem runsWithin_iff {α : Type} {r : ℕ} {p : Program Basis.standard r} {k n : ℕ}
    {enc : ℕ → α → List ℕ} {f : ℕ → α → List ℕ} {T : ℕ} :
    RunsWithin p k n enc f T ↔ ∀ (a : α) (W : ℕ), logWidth k n ≤ W →
      InputFits W (enc W a) ∧ ∃ m, ExecutesList W p (.init (enc W a)) (f W a) m ∧ m ≤ T := by
  constructor
  · intro h a W hW
    obtain ⟨hfit, hc⟩ := h W hW
    exact ⟨hfit a, hc a W rfl (hfit a)⟩
  · intro h W hW
    refine ⟨fun a => (h a W hW).1, ?_⟩
    rintro a w rfl -
    exact (h a w hW).2

/-- Three bits `1, 0, 1` in words of two bits: `[1, 1]`. -/
example : pack 2 (![1, 0, 1] : Bits 3) = [1, 1] := by decide

/-- The same bits in one word of three bits: `1 + 4 = 5`. -/
example : pack 3 (![1, 0, 1] : Bits 3) = [5] := by decide

/-- Two strings packed one after another, each starting a new word. -/
example : packAll 2 (len := ![1, 2]) (fun b => match b with
    | 0 => ![1] | 1 => ![0, 1]) = [1, 2] := by decide

/-- The program that halts at once, returning register `0`, which holds `0`. -/
def haltProg : Program Basis.standard 1 := [.halt 0]

/-- It returns its input, the list at address `0` of the initial memory, whenever the input
fits. -/
theorem haltProg_runsWithin {α : Type} (k n : ℕ) (enc : ℕ → α → List ℕ)
    (hfit : ∀ a W, logWidth k n ≤ W → InputFits W (enc W a)) :
    RunsWithin haltProg k n enc enc 1 := by
  refine runsWithin_iff.2 ?_
  intro a W hW
  refine ⟨hfit a W hW, 1, ⟨.init (enc W a), 0, 0, Relation.RelatesInSteps.refl _, rfl,
    outputList_init _, ?_, rfl⟩, le_rfl⟩
  simpa using (hfit a W hW).1

/-- It uses no address. -/
theorem haltProg_addressesBelow (W : ℕ) (input : List ℕ) :
    AddressesBelow W haltProg input 0 := by
  intro t m _
  refine ⟨fun d a h => ?_, fun a v h => ?_⟩ <;>
  · rcases t with ⟨pc, _⟩
    rcases pc with _ | _ | pc <;> simp [haltProg] at h

/-- No program runs within `0` steps, even on the empty input. -/
theorem not_runsWithin_zero {r : ℕ} (p : Program Basis.standard r) (k n : ℕ) :
    ¬ RunsWithin p k n (fun _ (_ : Unit) => []) (fun _ _ => []) 0 := by
  intro h
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ := runsWithin_iff.1 h () (logWidth k n) le_rfl
  omega

/-- An input of `2 ^ W` words never fits words of `W` bits, so no program runs within any
bound on it: padding an input, such as a seed, defeats `RunsWithin` instead of escaping it. -/
theorem not_runsWithin_of_long {r : ℕ} (p : Program Basis.standard r) (k n T : ℕ) :
    ¬ RunsWithin p k n (fun W (_ : Unit) => List.replicate (2 ^ W) 0) (fun _ _ => []) T := by
  intro h
  have := (runsWithin_iff.1 h () (logWidth k n) le_rfl).1.1
  simp [Fits] at this

/-- Every packed word fits a word. -/
theorem pack_lt {W ℓ : ℕ} (x : Bits ℓ) {v : ℕ} (hv : v ∈ pack W x) : v < 2 ^ W := by
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
  calc ∑ j ∈ Finset.range W,
        (if h : k.val * W + j < ℓ then (x ⟨k.val * W + j, h⟩).val * 2 ^ j else 0)
      ≤ ∑ j ∈ Finset.range W, 2 ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs with h
        · have := ZMod.val_lt (x ⟨k.val * W + j, h⟩)
          nlinarith [Nat.one_le_two_pow (n := j)]
        · exact Nat.zero_le _
    _ < 2 ^ W := by
        have := Nat.geomSum_eq (le_refl 2) W
        have h1 := Nat.one_le_two_pow (n := W)
        omega

/-- A packed string has at most `ℓ + W` words. -/
theorem length_pack_le (W : ℕ) {ℓ : ℕ} (x : Bits ℓ) : (pack W x).length ≤ ℓ + W := by
  simp only [pack, List.length_ofFn]
  exact (Nat.div_le_self _ _).trans (by omega)

theorem three_mul_lt_two_pow {W : ℕ} (hW : 4 ≤ W) : 3 * W < 2 ^ W := by
  induction W, hW using Nat.le_induction with
  | base => norm_num
  | succ W hW ih => rw [pow_succ]; omega

/-- A server's input fits every word length that is large enough. -/
theorem serverInput_fits {n s : ℕ} (P : PreprocessedPIRScheme n s) (b : Fin s)
    (a : Bits n × Bits (P.qlen b)) {W : ℕ} (hW : 4 + n + s + P.qlen b + P.dlen b ≤ W) :
    InputFits W (serverInput P b W a) := by
  have hW3 := three_mul_lt_two_pow (W := W) (by omega)
  have hnW : n < 2 ^ W := (by omega : n < W).trans Nat.lt_two_pow_self
  have hbW : b.val < 2 ^ W := (by omega : b.val < W).trans Nat.lt_two_pow_self
  refine ⟨?_, fun v hv => ?_⟩
  · have h1 := length_pack_le W a.2
    have h2 := length_pack_le W (P.prep b a.1)
    simp only [serverInput, List.length_append, List.length_cons, List.length_nil, Fits]
    omega
  · simp only [serverInput, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl) | hv) | hv
    · exact hnW
    · exact hbW
    · exact pack_lt _ hv
    · exact pack_lt _ hv

/-- No server of a scheme with at least one server answers within `0` steps: the final `halt`
is counted. -/
theorem not_serverWithin_zero {n s r : ℕ} [NeZero s] (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) : ¬ ServerWithin p k P 0 := by
  intro h
  let W := logWidth k n + 4 + n + s + P.qlen 0 + P.dlen 0
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ := runsWithin_iff.1 (h 0) (0, 0) W (by omega)
  omega

/-- A program that loads address `0` and halts. -/
def loadProg : Program Basis.standard 1 := [.op (.load 0 0), .halt 0]

/-- It does not use only addresses below `0`. -/
theorem not_loadProg_addressesBelow (W : ℕ) (input : List ℕ) :
    ¬ AddressesBelow W loadProg input 0 := by
  intro h
  have := (h (.init input) 0 (Relation.RelatesInSteps.refl _)).1 0 0 rfl
  simp at this

/-! ## Party instances, non-vacuity, the base width, packing

A tiny two-server scheme meets every party predicate with explicit programs (the reconstruction
reads one packed bit, so it also tests the bit order of `pack` on the machine); no party runs within
`0` steps; a seed too long to fit defeats `ClientQueryWithin` at every bound; `pack` has an inverse,
its bit order, and zero padding. -/

/-! ### Helpers -/

/-- A packed string has at most as many words as bits, at every `W ≥ 1`. -/
theorem length_pack_le_self {W ℓ : ℕ} (hW : 1 ≤ W) (x : Bits ℓ) : (pack W x).length ≤ ℓ := by
  simp only [pack, List.length_ofFn]
  obtain ⟨a, rfl⟩ : ∃ a, W = a + 1 := ⟨W - 1, by omega⟩
  rcases ℓ with _ | b
  · simp [Nat.div_eq_of_lt (show a < a + 1 by omega)]
  · apply Nat.div_le_of_le_mul
    rw [show b + 1 + (a + 1) - 1 = a + b + 1 by omega]
    nlinarith

/-- The empty string packs to no word, at every `W ≥ 1`. -/
theorem pack_bits_zero {W : ℕ} (hW : 1 ≤ W) (q : Bits 0) : pack W q = [] := by
  simp [pack, Nat.div_eq_of_lt (show W - 1 < W by omega)]

/-- The base width `logWidth 2 n` is at least `2`. -/
theorem two_le_of_logWidth {n W : ℕ} (hW : logWidth 2 n ≤ W) : 2 ≤ W := by
  simp only [logWidth] at hW
  omega

/-- At every `W ≥ logWidth 2 n`, the number `n + 2` is below `2 ^ W`. -/
theorem add_two_lt_two_pow {n W : ℕ} (hW : logWidth 2 n ≤ W) : n + 2 < 2 ^ W := by
  have hP : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h2P : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hpow : 2 ^ logWidth 2 n = 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := by
    rw [logWidth, pow_mul', sq]
  have hmono : 2 ^ logWidth 2 n ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
  generalize 2 ^ (Nat.log 2 n + 1) = P at *
  nlinarith

/-- At every `W ≥ logWidth 3 n`, the number `2n + 2` is below `2 ^ W`. -/
theorem two_mul_add_two_lt_two_pow {n W : ℕ} (hW : logWidth 3 n ≤ W) : 2 * n + 2 < 2 ^ W := by
  have hP : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h2P : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hpow : 2 ^ logWidth 3 n =
      2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := by
    rw [logWidth, pow_mul', pow_three, mul_assoc]
  have hmono : 2 ^ logWidth 3 n ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
  generalize 2 ^ (Nat.log 2 n + 1) = P at *
  nlinarith [Nat.mul_le_mul h2P h2P]

/-- `[n, c] ++ l` fits at `W ≥ logWidth 2 n` if `c ≤ n + 1` and `l` has at most `n` words. -/
theorem inputFits_cons_two {n c W : ℕ} {l : List ℕ} (hW : logWidth 2 n ≤ W) (hc : c ≤ n + 1)
    (hl : l.length ≤ n) (hlw : ∀ v ∈ l, v < 2 ^ W) : InputFits W ([n, c] ++ l) := by
  have h := add_two_lt_two_pow hW
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, Fits]
    omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl) | hv
    · exact (show v < 2 ^ W by omega)
    · exact (show v < 2 ^ W by omega)
    · exact hlw v hv

/-- Returns the input minus its first two words: writes `length - 2` at `2` and returns `2`. -/
def sliceProg : Program Basis.standard 2 :=
  [.op (.load 0 0), .op (.const 1 2), .op (Op.bin .sub 0 0 1), .op (.store 1 0), .halt 1]

/-- On an input `[u, v] ++ l` that fits, with `W ≥ 2`, `sliceProg` returns `l` in `5` steps. -/
theorem sliceProg_executes {W u v : ℕ} {l : List ℕ} (hW : 2 ≤ W)
    (hfit : InputFits W ([u, v] ++ l)) :
    ExecutesList W sliceProg (.init ([u, v] ++ l)) l 5 := by
  have hL : ([u, v] ++ l).length = l.length + 2 := by simp
  have h2 : Fits W 2 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hW)
  have hl : Fits W (([u, v] ++ l).length - 2) := hfit.1.of_le (by omega)
  let d0 : Data 2 := .init ([u, v] ++ l)
  let d1 := d0.set 0 ([u, v] ++ l).length
  let d2 := d1.set 1 2
  let d3 := d2.set 0 (([u, v] ++ l).length - 2)
  let d4 := d3.write 2 (([u, v] ++ l).length - 2)
  refine ⟨⟨4, d4⟩, 4, 2, ?_, rfl, ?_, ?_, rfl⟩
  · refine .head _ ⟨1, d1⟩ _ _ ?_ (.head _ ⟨2, d2⟩ _ _ ?_ (.head _ ⟨3, d3⟩ _ _ ?_ (.single ?_)))
    · exact step_op (p := sliceProg) (s := ⟨0, d0⟩) (o := .load 0 0) rfl rfl
    · exact step_op (p := sliceProg) (s := ⟨1, d1⟩) (o := .const 1 2) rfl (Data.put_of_fits h2)
    · exact step_op (p := sliceProg) (s := ⟨2, d2⟩) (o := Op.bin .sub 0 0 1) rfl
        (Data.put_of_fits hl)
    · exact step_op (p := sliceProg) (s := ⟨3, d3⟩) (o := .store 1 0) rfl rfl
  · apply List.ext_getElem
    · simp [outputList, d4, d3, Data.write, Function.update]
    · intro i h1 h2
      simp [outputList, d4, d3, d2, d1, d0, Data.write, Function.update]
      split_ifs with h3
      · omega
      rw [show 3 + i = (i + 2) + 1 by omega, Data.init_mem_succ]
      simp [List.getD_eq_getElem?_getD, h2]
  · have := hfit.1
    simp only [hL] at this
    simpa [Fits, Nat.add_comm] using this

/-- In reachable states of `sliceProg`, the load reads register `0 = 0`, the store `1 = 2`. -/
theorem sliceProg_reach {W : ℕ} {input : List ℕ} {t : State 2} {m : ℕ}
    (h : Runs W sliceProg (.init input) t m) :
    (t.pc = 0 → t.data.regs 0 = 0) ∧ (t.pc = 2 → t.data.regs 1 = 2) ∧
      (t.pc = 3 → t.data.regs 1 = 2) := by
  induction h with
  | refl => simp [State.init]
  | tail b c k _ h2 ih =>
    obtain ⟨_, ih2, _⟩ := ih
    rcases b with ⟨pc, d⟩
    simp only [Next] at h2
    rcases pc with _ | _ | _ | _ | _ | pc
    · simp [step, sliceProg] at h2; subst h2; simp
    · by_cases hf : Fits W 2 <;> simp [step, sliceProg, Data.put, hf] at h2
      subst h2; simp
    · by_cases hf : Fits W (d.regs 0 - d.regs 1) <;>
        simp [step, sliceProg, Data.put, hf] at h2
      subst h2; simpa using ih2 rfl
    · simp [step, sliceProg] at h2; subst h2; simp
    · simp [step, sliceProg] at h2
    · simp [step, sliceProg] at h2

/-- `sliceProg` uses only addresses below `3` (it loads `0` and stores at `2`), on every input. -/
theorem sliceProg_addressesBelow (W : ℕ) (input : List ℕ) : AddressesBelow W sliceProg input 3 := by
  intro t m h
  obtain ⟨h0, -, h3⟩ := sliceProg_reach h
  rcases t with ⟨pc, d⟩
  refine ⟨fun dr a hp => ?_, fun a v hp => ?_⟩
  · rcases pc with _ | _ | _ | _ | _ | pc <;> simp [sliceProg, Op.bin] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have := h0 rfl
    simp only at this ⊢
    omega
  · rcases pc with _ | _ | _ | _ | _ | pc <;> simp [sliceProg, Op.bin] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have := h3 rfl
    simp only at this ⊢
    omega

/-! ### A small scheme -/

/-- Two servers store and return `x` on the empty query; the client reads bit `i` of answer `0`. -/
def dlScheme (n : ℕ) : PreprocessedPIRScheme n 2 where
  slen := 0
  dlen _ := n
  qlen _ := 0
  alen _ := n
  prep _ x := x
  query _ _ _ := 0
  answer _ stored _ := stored
  reconstruct i _ ans := ans 0 i

/-- Positive `PrepWithin`: `dlScheme`'s preprocessing runs within `5` steps at `k = 2`. -/
theorem dlScheme_prepWithin (n : ℕ) : PrepWithin sliceProg 2 (dlScheme n) 5 := by
  intro b
  refine runsWithin_iff.2 ?_
  intro x W hW
  have hfit : InputFits W (prepInput (dlScheme n) b W x) :=
    inputFits_cons_two hW (by omega)
      (length_pack_le_self (by have := two_le_of_logWidth hW; omega) x) (fun v hv => pack_lt x hv)
  exact ⟨hfit, 5, sliceProg_executes (two_le_of_logWidth hW) hfit, le_rfl⟩

/-- `dlScheme`'s server input is `n`, `b` and the packed stored string: its query is empty. -/
theorem dlScheme_serverInput {n W : ℕ} (hW : 1 ≤ W) (b : Fin 2) (a : Bits n × Bits 0) :
    serverInput (dlScheme n) b W a = [n, b.val] ++ pack W a.1 := by
  simp [serverInput, pack_bits_zero hW a.2, dlScheme]

/-- Positive `ServerWithin`: `dlScheme`'s server answers within `5` steps at `k = 2`. -/
theorem dlScheme_serverWithin (n : ℕ) : ServerWithin sliceProg 2 (dlScheme n) 5 := by
  intro b
  refine runsWithin_iff.2 ?_
  intro a W hW
  have hW1 : 1 ≤ W := by have := two_le_of_logWidth hW; omega
  have hfit : InputFits W ([n, b.val] ++ pack W a.1) :=
    inputFits_cons_two hW (by omega) (length_pack_le_self hW1 a.1) (fun v hv => pack_lt a.1 hv)
  rw [dlScheme_serverInput hW1 b a]
  exact ⟨hfit, 5, sliceProg_executes (two_le_of_logWidth hW) hfit, le_rfl⟩

/-- Positive `ServerFromDBWithin`: `5` steps at `k = 2`, addresses below `3`. -/
theorem dlScheme_serverFromDBWithin (n : ℕ) :
    ServerFromDBWithin sliceProg 2 (dlScheme n) 5 3 := by
  intro b
  refine ⟨runsWithin_iff.2 fun a W hW => ?_, fun a W _ _ => sliceProg_addressesBelow W _⟩
  have hW1 : 1 ≤ W := by have := two_le_of_logWidth hW; omega
  have hfit : InputFits W ([n, b.val] ++ pack W a.1) :=
    inputFits_cons_two hW (by omega) (length_pack_le_self hW1 a.1) (fun v hv => pack_lt a.1 hv)
  have hq : pack W a.2 = [] := pack_bits_zero hW1 a.2
  have hin : serverDBInput (dlScheme n) b W a = [n, b.val] ++ pack W a.1 := by
    simp [serverDBInput, hq]
  rw [hin]
  exact ⟨hfit, 5, sliceProg_executes (two_le_of_logWidth hW) hfit, le_rfl⟩

/-- Writes `0` at address `0` and returns `0`: the output is the empty list. -/
def emptyProg : Program Basis.standard 1 := [.op (.store 0 0), .halt 0]

/-- Positive `ClientQueryWithin`: `dlScheme`'s empty queries take `2` steps at `k = 2`. -/
theorem dlScheme_clientQueryWithin (n : ℕ) : ClientQueryWithin emptyProg 2 (dlScheme n) 2 := by
  refine runsWithin_iff.2 ?_
  intro a W hW
  have hW1 : 1 ≤ W := by have := two_le_of_logWidth hW; omega
  have hq : pack W a.2 = [] := pack_bits_zero hW1 a.2
  have hin : queryInput (dlScheme n) W a = [n, a.1.val] ++ [] := by
    simp [queryInput, hq]
  have hout : packAll W ((dlScheme n).query a.1 a.2) = [] := by
    simp only [packAll, List.flatMap_eq_nil_iff]
    exact fun b _ => pack_bits_zero hW1 _
  rw [hin]
  rw [hout]
  refine ⟨inputFits_cons_two hW (by omega) (by simp) (by simp), 2, ?_, le_rfl⟩
  refine ⟨⟨1, (Data.init ([n, a.1.val] ++ [])).write 0 0⟩, 1, 0, .single ?_, rfl, ?_, ?_, rfl⟩
  · exact step_op (p := emptyProg) (s := .init _) (o := .store 0 0) rfl rfl
  · simp [outputList]
  · simp [Fits]

/-! ### Non-vacuity: no party runs within `0` steps -/

/-- Non-vacuity: no client `Query` runs within `0` steps (the final `halt` is counted). -/
theorem not_clientQueryWithin_zero {n s r : ℕ} [NeZero n] (p : Program Basis.standard r)
    (k : ℕ) (P : PreprocessedPIRScheme n s) : ¬ ClientQueryWithin p k P 0 := by
  intro h
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ := runsWithin_iff.1 h (0, 0) (logWidth k n) le_rfl
  omega

/-- Non-vacuity: no client `Reconstruct` runs within `0` steps. -/
theorem not_clientReconstructWithin_zero {n s r : ℕ} [NeZero n] (p : Program Basis.standard r)
    (k : ℕ) (P : PreprocessedPIRScheme n s) : ¬ ClientReconstructWithin p k P 0 := by
  intro h
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ :=
    runsWithin_iff.1 h (0, 0, 0) (logWidth k n) le_rfl
  omega

/-- Non-vacuity: no preprocessing runs within `0` steps. -/
theorem not_prepWithin_zero {n s r : ℕ} [NeZero s] (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) : ¬ PrepWithin p k P 0 := by
  intro h
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ := runsWithin_iff.1 (h 0) 0 (logWidth k n) le_rfl
  omega

/-- Non-vacuity: no server answers from the database within `0` steps, whatever the bound `A`. -/
theorem not_serverFromDBWithin_zero {n s r : ℕ} [NeZero s] (p : Program Basis.standard r)
    (k A : ℕ) (P : PreprocessedPIRScheme n s) : ¬ ServerFromDBWithin p k P 0 A := by
  intro h
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ :=
    runsWithin_iff.1 (h 0).1 (0, 0) (logWidth k n) le_rfl
  omega

/-! ### Inputs at the base width -/

/-- Base-width fit: with a seed of at most `n` bits, the `Query` input fits at `logWidth 2 n`. -/
theorem queryInput_fits {n s W : ℕ} (P : PreprocessedPIRScheme n s) (hslen : P.slen ≤ n)
    (hW : logWidth 2 n ≤ W) (a : Fin n × Bits P.slen) : InputFits W (queryInput P W a) :=
  inputFits_cons_two hW (by omega)
    ((length_pack_le_self (by have := two_le_of_logWidth hW; omega) a.2).trans hslen)
    (fun v hv => pack_lt a.2 hv)

/-- A seed of `W · 2 ^ W` bits, `W = logWidth k n`, defeats `ClientQueryWithin` at every bound. -/
theorem not_clientQueryWithin_of_long_seed {n s r : ℕ} [NeZero n] (p : Program Basis.standard r)
    (k T : ℕ) (P : PreprocessedPIRScheme n s)
    (hlong : logWidth k n * 2 ^ logWidth k n ≤ P.slen) : ¬ ClientQueryWithin p k P T := by
  intro h
  have hfit := (runsWithin_iff.1 h (0, 0) (logWidth k n) le_rfl).1.1
  simp only [queryInput, pack, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn, Fits] at hfit
  set W := logWidth k n
  have h2 : 2 < 2 ^ W := by have := Nat.zero_le ((P.slen + W - 1) / W); omega
  have hW : 2 ≤ W := by
    by_contra hW
    interval_cases W <;> simp at h2
  have : 2 ^ W ≤ (P.slen + W - 1) / W :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
  omega

/-! ### Unpacking -/

/-- Reads bits back from words: bit `i` is the coefficient of `2 ^ (i % W)` in word `i / W`. -/
def unpack (W ℓ : ℕ) (ws : List ℕ) : Bits ℓ :=
  fun i => ((ws.getD (i.val / W) 0 / 2 ^ (i.val % W) % 2 : ℕ) : F2)

/-- Bit `j` of `∑_{j' < W} f j' · 2 ^ j'`, for bits `f j'`, is `f j` below `W` and `0` above. -/
theorem sum_bits_div_mod (W : ℕ) (f : ℕ → ℕ) (hf : ∀ j, f j < 2) (j : ℕ) :
    (∑ j' ∈ Finset.range W, f j' * 2 ^ j') / 2 ^ j % 2 = if j < W then f j else 0 := by
  induction W generalizing f j with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ']
    have hs : ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ (j' + 1) =
        2 * ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ => by ring
    rw [hs]
    have h0 := hf 0
    cases j with
    | zero => simp; omega
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (2 * ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' + f 0 * 2 ^ 0) / 2 =
          ∑ j' ∈ Finset.range W, f (j' + 1) * 2 ^ j' := by simp; omega
      rw [hdiv, ih (fun j' => f (j' + 1)) (fun j' => hf _) j]
      simp

/-- The word of `pack W x` at index `k` is the sum of bits `kW + j` of `x` times `2 ^ j`. -/
theorem pack_getD {W ℓ : ℕ} (x : Bits ℓ) {k : ℕ} (hk : k < (ℓ + W - 1) / W) :
    (pack W x).getD k 0 = ∑ j ∈ Finset.range W,
      (if h : k * W + j < ℓ then (x ⟨k * W + j, h⟩).val else 0) * 2 ^ j := by
  rw [List.getD_eq_getElem _ _ (by simpa [pack] using hk)]
  simp only [pack, List.getElem_ofFn]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Bit `i` of `x` lies in a word of `pack W x`: word `i / W` exists, at every `W ≥ 1`. -/
theorem div_lt_length_pack {W ℓ : ℕ} (hW : 1 ≤ W) (x : Bits ℓ) (i : Fin ℓ) :
    i.val / W < (pack W x).length := by
  have hdm : i.val / W * W + i.val % W = i.val := Nat.div_add_mod' _ _
  simp only [pack, List.length_ofFn]
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), Nat.add_mul, one_mul]
  have := i.isLt
  omega

/-- Bit order: bit `i` of `x` is bit `i % W` of word `i / W` of `pack W x`, at every `W ≥ 1`. -/
theorem pack_bit {W ℓ : ℕ} (hW : 1 ≤ W) (x : Bits ℓ) (i : Fin ℓ) :
    (pack W x).getD (i.val / W) 0 / 2 ^ (i.val % W) % 2 = (x i).val := by
  have hdm : i.val / W * W + i.val % W = i.val := Nat.div_add_mod' _ _
  have hk : i.val / W < (ℓ + W - 1) / W := by simpa [pack] using div_lt_length_pack hW x i
  rw [pack_getD x hk,
    sum_bits_div_mod W _ (fun j => by split_ifs <;> first | exact ZMod.val_lt _ | norm_num),
    ite_eq_left_of_eq_true _ _ (eq_true (Nat.mod_lt _ (by omega))),
    dite_eq_left_of_eq_true (eq_true (by omega))]
  have : (⟨i.val / W * W + i.val % W, by omega⟩ : Fin ℓ) = i := Fin.ext hdm
  rw [this]

/-- Round trip: unpacking a packed string returns it, at every word length `W ≥ 1`. -/
theorem unpack_pack {W ℓ : ℕ} (hW : 1 ≤ W) (x : Bits ℓ) : unpack W ℓ (pack W x) = x := by
  funext i
  simp only [unpack, pack_bit hW x i, ZMod.natCast_zmod_val]

/-- Padding: every bit position at or beyond `ℓ` of a packed word reads `0`. -/
theorem pack_padding {W ℓ : ℕ} (x : Bits ℓ) {k j : ℕ} (hk : k < (ℓ + W - 1) / W) (hj : j < W)
    (hpad : ℓ ≤ k * W + j) : (pack W x).getD k 0 / 2 ^ j % 2 = 0 := by
  rw [pack_getD x hk,
    sum_bits_div_mod W _ (fun j => by split_ifs <;> first | exact ZMod.val_lt _ | norm_num) j,
    ite_eq_left_of_eq_true _ _ (eq_true hj), dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Length: a packed string has `⌈ℓ / W⌉` words. -/
example (W ℓ : ℕ) (x : Bits ℓ) : (pack W x).length = (ℓ + W - 1) / W := by simp [pack]

/-! ### A reconstruction that reads one packed bit -/

/-- Loads word `i / W + 3`, shifts it right by `i % W`, masks with `1`, and returns `[bit]`. -/
def bitProg : Program Basis.standard 4 :=
  [.op (.const 1 2), .op (.load 0 1), .op (Op.width 2), .op (Op.bin .div 3 0 2),
    .op (Op.bin .mod 0 0 2), .op (.const 2 3), .op (Op.bin .add 3 3 2), .op (.load 3 3),
    .op (Op.bin .shiftRight 3 3 0), .op (.const 2 1), .op (Op.bin .and 3 3 2), .op (.store 1 3),
    .op (.store 2 2), .halt 2]

/-- On a fitting `[n, i] ++ (u ++ v)`, `bitProg` returns bit `i % W` of `u[i / W]` in `14` steps. -/
theorem bitProg_executes {W n i : ℕ} {u v : List ℕ} (hW : 2 ≤ W)
    (hfit : InputFits W ([n, i] ++ (u ++ v))) (hi : i / W < u.length) :
    ExecutesList W bitProg (.init ([n, i] ++ (u ++ v)))
      [u.getD (i / W) 0 >>> (i % W) &&& 1] 14 := by
  set input := [n, i] ++ (u ++ v) with hinput
  have hlen : input.length = u.length + v.length + 2 := by simp [hinput]
  have hpow : 4 ≤ 2 ^ W := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
  have hiW : i < 2 ^ W := hfit.2 i (by simp [hinput])
  have hword : u.getD (i / W) 0 < 2 ^ W :=
    hfit.2 _ (by
      rw [List.getD_eq_getElem _ _ hi]
      simp [hinput, List.getElem_mem])
  have hmem : (Data.init input : Data 4).mem (i / W + 3) = u.getD (i / W) 0 := by
    rw [show i / W + 3 = (i / W + 2) + 1 by omega, Data.init_mem_succ]
    simp [hinput, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
  have hfit1 : Fits W 1 := by unfold Fits; omega
  have hfit2 : Fits W 2 := by unfold Fits; omega
  have hfit3 : Fits W 3 := by unfold Fits; omega
  have hdiv : Fits W (i / W) := lt_of_le_of_lt (Nat.div_le_self _ _) hiW
  have hmod : Fits W (i % W) := lt_of_le_of_lt (Nat.mod_le _ _) hiW
  have hadd : Fits W (i / W + 3) := by
    have := hfit.1
    unfold Fits at this ⊢
    omega
  have hshift : Fits W (u.getD (i / W) 0 >>> (i % W)) :=
    lt_of_le_of_lt (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _) hword
  have hand : Fits W (u.getD (i / W) 0 >>> (i % W) &&& 1) :=
    lt_of_le_of_lt (by rw [Nat.and_one_is_mod]; omega) hpow
  let w := u.getD (i / W) 0
  let d0 : Data 4 := .init input
  let d1 := d0.set 1 2
  let d2 := d1.set 0 i
  let d3 := d2.set 2 W
  let d4 := d3.set 3 (i / W)
  let d5 := d4.set 0 (i % W)
  let d6 := d5.set 2 3
  let d7 := d6.set 3 (i / W + 3)
  let d8 := d7.set 3 (d7.mem (i / W + 3))
  let d9 := d8.set 3 (d7.mem (i / W + 3) >>> (i % W))
  let d10 := d9.set 2 1
  let d11 := d10.set 3 (d7.mem (i / W + 3) >>> (i % W) &&& 1)
  let d12 := d11.write 2 (d7.mem (i / W + 3) >>> (i % W) &&& 1)
  let d13 := d12.write 1 1
  have hd7 : d7.mem (i / W + 3) = w := hmem
  refine ⟨⟨13, d13⟩, 13, 1, ?_, rfl, ?_, ?_, rfl⟩
  · refine .head _ ⟨1, d1⟩ _ _ ?_ <| .head _ ⟨2, d2⟩ _ _ ?_ <| .head _ ⟨3, d3⟩ _ _ ?_ <|
      .head _ ⟨4, d4⟩ _ _ ?_ <| .head _ ⟨5, d5⟩ _ _ ?_ <| .head _ ⟨6, d6⟩ _ _ ?_ <|
      .head _ ⟨7, d7⟩ _ _ ?_ <| .head _ ⟨8, d8⟩ _ _ ?_ <| .head _ ⟨9, d9⟩ _ _ ?_ <|
      .head _ ⟨10, d10⟩ _ _ ?_ <| .head _ ⟨11, d11⟩ _ _ ?_ <| .head _ ⟨12, d12⟩ _ _ ?_ <|
      .single ?_
    · exact step_op (p := bitProg) (s := ⟨0, d0⟩) (o := .const 1 2) rfl (Data.put_of_fits hfit2)
    · exact step_op (p := bitProg) (s := ⟨1, d1⟩) (o := .load 0 1) rfl rfl
    · exact step_op (p := bitProg) (s := ⟨2, d2⟩) (o := Op.width 2) rfl (Op.eval_width W 2 d2)
    · exact step_op (p := bitProg) (s := ⟨3, d3⟩) (o := Op.bin .div 3 0 2) rfl
        (Data.put_of_fits hdiv)
    · exact step_op (p := bitProg) (s := ⟨4, d4⟩) (o := Op.bin .mod 0 0 2) rfl
        (Data.put_of_fits hmod)
    · exact step_op (p := bitProg) (s := ⟨5, d5⟩) (o := .const 2 3) rfl (Data.put_of_fits hfit3)
    · exact step_op (p := bitProg) (s := ⟨6, d6⟩) (o := Op.bin .add 3 3 2) rfl
        (Data.put_of_fits hadd)
    · exact step_op (p := bitProg) (s := ⟨7, d7⟩) (o := .load 3 3) rfl rfl
    · exact step_op (p := bitProg) (s := ⟨8, d8⟩) (o := Op.bin .shiftRight 3 3 0) rfl
        (Data.put_of_fits (show Fits W (d7.mem (i / W + 3) >>> (i % W)) by rw [hd7]; exact hshift))
    · exact step_op (p := bitProg) (s := ⟨9, d9⟩) (o := .const 2 1) rfl (Data.put_of_fits hfit1)
    · exact step_op (p := bitProg) (s := ⟨10, d10⟩) (o := Op.bin .and 3 3 2) rfl
        (Data.put_of_fits
          (show Fits W (d7.mem (i / W + 3) >>> (i % W) &&& 1) by rw [hd7]; exact hand))
    · exact step_op (p := bitProg) (s := ⟨11, d11⟩) (o := .store 1 3) rfl rfl
    · exact step_op (p := bitProg) (s := ⟨12, d12⟩) (o := .store 2 2) rfl rfl
  · simp [outputList, d13, d12, Data.write, Function.update, hd7, w]
  · show 1 + 1 < 2 ^ W
    omega

/-- Positive `ClientReconstructWithin`: `bitProg` reads the output bit in `14` steps at `k = 3`. -/
theorem dlScheme_clientReconstructWithin (n : ℕ) :
    ClientReconstructWithin bitProg 3 (dlScheme n) 14 := by
  refine runsWithin_iff.2 ?_
  intro a W hW
  have hW2 : 2 ≤ W := by simp only [logWidth] at hW; omega
  have hW1 : 1 ≤ W := by omega
  have hq : pack W a.2.1 = [] := pack_bits_zero hW1 a.2.1
  have hans : packAll W a.2.2 = pack W (a.2.2 0) ++ pack W (a.2.2 1) := by
    simp [packAll, List.finRange_succ]
  have hin : reconstructInput (dlScheme n) W a =
      [n, a.1.val] ++ (pack W (a.2.2 0) ++ pack W (a.2.2 1)) := by
    simp [reconstructInput, hq, hans]
  rw [hin]
  have hk : a.1.val / W < (pack W (a.2.2 0)).length := div_lt_length_pack hW1 (a.2.2 0) a.1
  have hfit : InputFits W ([n, a.1.val] ++ (pack W (a.2.2 0) ++ pack W (a.2.2 1))) := by
    have h := two_mul_add_two_lt_two_pow hW
    have h0 := length_pack_le_self hW1 (a.2.2 0)
    have h1 := length_pack_le_self hW1 (a.2.2 1)
    have hi := a.1.isLt
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Fits]
      change (pack W (a.2.2 0)).length ≤ n at h0
      change (pack W (a.2.2 1)).length ≤ n at h1
      omega
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl) | hv | hv
      · unfold Fits; omega
      · unfold Fits; omega
      · exact pack_lt _ hv
      · exact pack_lt _ hv
  refine ⟨hfit, 14, ?_, le_rfl⟩
  have h := bitProg_executes hW2 hfit hk
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, pack_bit hW1 (a.2.2 0) a.1] at h
  exact h

/-! ## Input layout, outputs and the store clause

Instances whose seed, queries and answers are not empty pin where the seed sits in the client's
inputs, where the query sits in a server's input, that `Query` outputs the queries and a server its
answer (not its stored string), and that `AddressesBelow` bounds stores as well as loads. -/

/-! ### Query: the seed is in the input and the queries are the output -/

/-- One server, whose query is the client's seed of `n` bits. -/
def r2cSeedEcho (n : ℕ) : PreprocessedPIRScheme n 1 where
  slen := n
  dlen _ := 0
  qlen _ := n
  alen _ := 0
  prep _ _ := 0
  query _ ω _ := ω
  answer _ _ _ := 0
  reconstruct _ _ _ := 0

/-- `Query` returns the packed queries, which here are the packed seed that follows `[n, i]`.
False if the seed is not right after `[n, i]`, or if the output is not the packed queries. -/
theorem r2c_seedEcho_clientQueryWithin (n : ℕ) :
    ClientQueryWithin sliceProg 2 (r2cSeedEcho n) 5 := by
  refine runsWithin_iff.2 ?_
  intro a W hW
  have hfit : InputFits W (queryInput (r2cSeedEcho n) W a) := queryInput_fits _ le_rfl hW a
  have hout : packAll W ((r2cSeedEcho n).query a.1 a.2) = pack W a.2 := by
    simp [packAll, r2cSeedEcho, List.finRange_succ]
  refine ⟨hfit, 5, ?_, le_rfl⟩
  rw [hout]
  exact sliceProg_executes (two_le_of_logWidth hW) hfit

/-! ### Server: the query is in the input, and the answer (not `DB'`) is the output -/

/-- The packing of a one-bit string is one word, the bit. -/
theorem r2c_pack_one {W : ℕ} (hW : 1 ≤ W) (c : F2) : pack W (![c] : Bits 1) = [c.val] := by
  have h1 : W / W = 1 := Nat.div_self (by omega)
  apply List.ext_getElem
  · simp [pack, h1]
  · intro i hi _
    have hi0 : i = 0 := by simp [pack, h1] at hi; omega
    subst hi0
    simp only [pack, List.getElem_ofFn, List.getElem_cons_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have : ¬ j < 1 := by omega
      simp [this]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- Two servers. Each receives two query bits, stores two zero bits, and returns query bit `b`. -/
def r2cQueryBit (n : ℕ) : PreprocessedPIRScheme n 2 where
  slen := 0
  dlen _ := 2
  qlen _ := 2
  alen _ := 1
  prep _ _ := 0
  query _ _ _ := 0
  answer b _ q := ![q b]
  reconstruct _ _ _ := 0

/-- Server `b` reads bit `b` of the packed query that follows `[n, b]`, and returns it. False if
the query is missing or comes after `DB'`, or if the output is `DB'_b` in place of the answer. -/
theorem r2c_queryBit_serverWithin (n : ℕ) : ServerWithin bitProg 3 (r2cQueryBit n) 14 := by
  intro b
  refine runsWithin_iff.2 ?_
  intro a W hW
  have hW3 : 3 ≤ W := by simp only [logWidth] at hW; omega
  have hW1 : 1 ≤ W := by omega
  have hin : serverInput (r2cQueryBit n) b W a =
      [n, b.val] ++ (pack W a.2 ++ pack W (0 : Bits 2)) := by
    simp [serverInput, r2cQueryBit]
  have hk : b.val / W < (pack W a.2).length := div_lt_length_pack hW1 a.2 b
  have hfit : InputFits W ([n, b.val] ++ (pack W a.2 ++ pack W (0 : Bits 2))) := by
    have h := two_mul_add_two_lt_two_pow hW
    have h8 : 8 ≤ 2 ^ W := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW3
    have h0 := length_pack_le_self hW1 a.2
    have h1 := length_pack_le_self hW1 (0 : Bits 2)
    have hb := b.isLt
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Fits]
      change (pack W a.2).length ≤ 2 at h0
      omega
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl) | hv | hv
      · unfold Fits; omega
      · unfold Fits; omega
      · exact pack_lt _ hv
      · exact pack_lt _ hv
  rw [hin]
  refine ⟨hfit, 14, ?_, le_rfl⟩
  have h := bitProg_executes (by omega) hfit hk
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, pack_bit hW1 a.2 b] at h
  have hout : pack W ((r2cQueryBit n).answer b ((r2cQueryBit n).prep b a.1) a.2) =
      [(a.2 b).val] := r2c_pack_one hW1 _
  rw [hout]
  exact h

/-! ### Reconstruct: the seed is in the input, before the answers -/

/-- At every `W ≥ logWidth 3 n`, the number `3n + 2` is below `2 ^ W`. -/
theorem r2c_three_mul_add_two_lt_two_pow {n W : ℕ} (hW : logWidth 3 n ≤ W) :
    3 * n + 2 < 2 ^ W := by
  have hP : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h2P : 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (Nat.log 2 n + 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hpow : 2 ^ logWidth 3 n =
      2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := by
    rw [logWidth, pow_mul', pow_three, mul_assoc]
  have hmono : 2 ^ logWidth 3 n ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW
  generalize 2 ^ (Nat.log 2 n + 1) = P at *
  nlinarith [Nat.mul_le_mul h2P h2P]

/-- Two servers with answers of `n` bits; the client outputs bit `i` of its seed. -/
def r2cSeedBit (n : ℕ) : PreprocessedPIRScheme n 2 where
  slen := n
  dlen _ := 0
  qlen _ := 0
  alen _ := n
  prep _ _ := 0
  query _ _ _ := 0
  answer _ _ _ := 0
  reconstruct i ω _ := ω i

/-- `Reconstruct` reads bit `i` of the packed seed that follows `[n, i]`. False if the seed is
missing from the input or comes after the answers. -/
theorem r2c_seedBit_clientReconstructWithin (n : ℕ) :
    ClientReconstructWithin bitProg 3 (r2cSeedBit n) 14 := by
  refine runsWithin_iff.2 ?_
  intro a W hW
  have hW2 : 2 ≤ W := by simp only [logWidth] at hW; omega
  have hW1 : 1 ≤ W := by omega
  have hans : packAll W a.2.2 = pack W (a.2.2 0) ++ pack W (a.2.2 1) := by
    simp [packAll, List.finRange_succ]
  have hin : reconstructInput (r2cSeedBit n) W a =
      [n, a.1.val] ++ (pack W a.2.1 ++ (pack W (a.2.2 0) ++ pack W (a.2.2 1))) := by
    simp [reconstructInput, hans]
  rw [hin]
  have hk : a.1.val / W < (pack W a.2.1).length := div_lt_length_pack hW1 a.2.1 a.1
  have hfit : InputFits W
      ([n, a.1.val] ++ (pack W a.2.1 ++ (pack W (a.2.2 0) ++ pack W (a.2.2 1)))) := by
    have h := r2c_three_mul_add_two_lt_two_pow hW
    have hs := length_pack_le_self hW1 a.2.1
    have h0 := length_pack_le_self hW1 (a.2.2 0)
    have h1 := length_pack_le_self hW1 (a.2.2 1)
    have hi := a.1.isLt
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, Fits]
      change (pack W a.2.1).length ≤ n at hs
      change (pack W (a.2.2 0)).length ≤ n at h0
      change (pack W (a.2.2 1)).length ≤ n at h1
      omega
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with (rfl | rfl) | hv | hv | hv
      · unfold Fits; omega
      · unfold Fits; omega
      · exact pack_lt _ hv
      · exact pack_lt _ hv
      · exact pack_lt _ hv
  refine ⟨hfit, 14, ?_, le_rfl⟩
  have h := bitProg_executes hW2 hfit hk
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, pack_bit hW1 a.2.1 a.1] at h
  exact h

/-! ### Addresses: the `store` clause -/

/-- Loads the constant `5` and stores at address `5`. -/
def r2cStoreProg : Program Basis.standard 1 := [.op (.const 0 5), .op (.store 0 0), .halt 0]

/-- It does not use only addresses below `5`: the `store` clause of `AddressesBelow` binds. -/
theorem r2c_not_storeProg_addressesBelow {W : ℕ} (hW : 3 ≤ W) (input : List ℕ) :
    ¬ AddressesBelow W r2cStoreProg input 5 := by
  intro h
  have h5 : Fits W 5 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hW)
  have hrun : Runs W r2cStoreProg (.init input) ⟨1, (Data.init input).set 0 5⟩ 1 :=
    .single (step_op (p := r2cStoreProg) (s := .init input) (o := .const 0 5) rfl
      (Data.put_of_fits h5))
  have := (h _ 1 hrun).2 0 0 rfl
  simp at this

/-! ### The lengths program -/

/-- Word-RAM runs are deterministic: a run that reaches a halting state determines that state and
its number of steps. -/
theorem runs_halt_unique {w r : ℕ} {p : Program Basis.standard r} {s t t' : State r}
    {m m' v v' : ℕ} (h : Runs w p s t m) (hh : step w p t = .halt v)
    (h' : Runs w p s t' m') (hh' : step w p t' = .halt v') : t = t' ∧ m = m' := by
  induction m generalizing s m' with
  | zero =>
    obtain rfl := Relation.RelatesInSteps.zero h
    cases m' with
    | zero => exact ⟨Relation.RelatesInSteps.zero h', rfl⟩
    | succ m' =>
      obtain ⟨u, hu, -⟩ := Relation.RelatesInSteps.succ' h'
      have hu' := hu
      unfold Next at hu'
      rw [hh] at hu'
      cases hu'
  | succ m ih =>
    obtain ⟨u, hu, hut⟩ := Relation.RelatesInSteps.succ' h
    cases m' with
    | zero =>
      obtain rfl := Relation.RelatesInSteps.zero h'
      have hu' := hu
      unfold Next at hu'
      rw [hh'] at hu'
      cases hu'
    | succ m' =>
      obtain ⟨u', hu', hut'⟩ := Relation.RelatesInSteps.succ' h'
      have e1 : step w p s = .next u := hu
      have e2 : step w p s = .next u' := hu'
      rw [e1] at e2
      cases e2
      obtain ⟨rfl, rfl⟩ := ih hut hut'
      exact ⟨rfl, rfl⟩

/-- A list-valued run is determined by the program, the word length and the starting state: its
list and its number of steps are unique. -/
theorem executesList_unique {w r : ℕ} {p : Program Basis.standard r} {s : State r}
    {l l' : List ℕ} {m m' : ℕ} (h : ExecutesList w p s l m) (h' : ExecutesList w p s l' m') :
    l = l' ∧ m = m' := by
  obtain ⟨t, k, v, hr, hh, rfl, -, rfl⟩ := h
  obtain ⟨t', k', v', hr', hh', rfl, -, rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := runs_halt_unique hr hh hr' hh'
  rw [hh] at hh'
  cases hh'
  exact ⟨rfl, rfl⟩

/-- One lengths program fixes every length: two schemes for the same `n` and `s` that pass
`LengthsWithin` with the same program have the same lengths list, whatever their time bounds.
Since the program is fixed before `n`, a family's lengths are what one program computes from
`n` alone, so a family cannot carry information in the length of its seed or its messages. -/
theorem schemeLengths_eq_of_lengthsWithin {n s r k T T' : ℕ} {p : Program Basis.standard r}
    {P Q : PreprocessedPIRScheme n s} (hP : LengthsWithin p k P T)
    (hQ : LengthsWithin p k Q T') : schemeLengths P = schemeLengths Q := by
  obtain ⟨-, m, hm, -⟩ := runsWithin_iff.1 hP () (logWidth k n) le_rfl
  obtain ⟨-, m', hm', -⟩ := runsWithin_iff.1 hQ () (logWidth k n) le_rfl
  exact (executesList_unique hm hm').1

/-- The same, field by field: the seed length and every server's query, answer and stored
lengths agree. -/
theorem lengths_eq_of_lengthsWithin {n s r k T T' : ℕ} {p : Program Basis.standard r}
    {P Q : PreprocessedPIRScheme n s} (hP : LengthsWithin p k P T)
    (hQ : LengthsWithin p k Q T') :
    P.slen = Q.slen ∧ P.qlen = Q.qlen ∧ P.alen = Q.alen ∧ P.dlen = Q.dlen := by
  have h := schemeLengths_eq_of_lengthsWithin hP hQ
  simp only [schemeLengths, clientLengths, List.cons_append, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h23, h4⟩ := List.append_inj h2 (by simp)
  obtain ⟨h2', h3⟩ := List.append_inj h23 (by simp)
  exact ⟨h1, List.ofFn_injective h2', List.ofFn_injective h3, List.ofFn_injective h4⟩

/-- A scheme with no servers and an `n`-bit seed; its lengths list is `[n]`. -/
def seedOnly (n : ℕ) : PreprocessedPIRScheme n 0 where
  slen := n
  dlen := Fin.elim0
  qlen := Fin.elim0
  alen := Fin.elim0
  prep b := b.elim0
  query _ _ b := b.elim0
  answer b := b.elim0
  reconstruct _ _ _ := 0

/-- Positive `LengthsWithin`: `halt` returns its input `[n]`, which is `seedOnly n`'s lengths
list, in one step at `k = 1`. -/
theorem seedOnly_lengthsWithin (n : ℕ) : LengthsWithin haltProg 1 (seedOnly n) 1 := by
  have hl : schemeLengths (seedOnly n) = [n] := by simp [schemeLengths, clientLengths, seedOnly]
  unfold LengthsWithin
  rw [hl]
  refine haltProg_runsWithin (α := Unit) 1 n (fun _ _ => [n]) fun _ W hW => ?_
  have hW' : Nat.log 2 n + 1 ≤ W := by simpa [logWidth] using hW
  have hn : n < 2 ^ W :=
    (Nat.lt_pow_succ_log_self one_lt_two n).trans_le (Nat.pow_le_pow_right two_pos hW')
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  simp [InputFits, Fits, hn, h1]

/-- Non-vacuity: no lengths program runs within `0` steps. -/
theorem not_lengthsWithin_zero {n s r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) : ¬ LengthsWithin p k P 0 := by
  intro h
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ := runsWithin_iff.1 h () (logWidth k n) le_rfl
  omega

/-! ### The client's lengths -/

/-- One client-lengths program fixes the client's lengths list, even when the two runs use
different word-length constants: both runs are compared at a word length admitted for both. -/
theorem clientLengths_list_eq {n s r k k' T T' : ℕ}
    {p : Program Basis.standard r} {P Q : PreprocessedPIRScheme n s}
    (hP : ClientLengthsWithin p k P T) (hQ : ClientLengthsWithin p k' Q T') :
    clientLengths P = clientLengths Q := by
  obtain ⟨-, m, hm, -⟩ :=
    runsWithin_iff.1 hP () (max (logWidth k n) (logWidth k' n)) (le_max_left _ _)
  obtain ⟨-, m', hm', -⟩ :=
    runsWithin_iff.1 hQ () (max (logWidth k n) (logWidth k' n)) (le_max_right _ _)
  exact (executesList_unique hm hm').1

/-- One client-lengths program fixes the client's lengths: two schemes for the same `n` and `s`
that pass `ClientLengthsWithin` with the same program, at any word-length constants, have the
same seed, query and answer lengths. Where a statement fixes this program before a parameter such
as `ε`, these lengths do not depend on it. -/
theorem clientLengths_eq_of_clientLengthsWithin {n s r k k' T T' : ℕ}
    {p : Program Basis.standard r} {P Q : PreprocessedPIRScheme n s}
    (hP : ClientLengthsWithin p k P T) (hQ : ClientLengthsWithin p k' Q T') :
    P.slen = Q.slen ∧ P.qlen = Q.qlen ∧ P.alen = Q.alen := by
  have h := clientLengths_list_eq hP hQ
  simp only [clientLengths, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h2', h3⟩ := List.append_inj h2 (by simp)
  exact ⟨h1, List.ofFn_injective h2', List.ofFn_injective h3⟩

/-- Non-vacuity: no client-lengths program runs within `0` steps. -/
theorem not_clientLengthsWithin_zero {n s r : ℕ} (p : Program Basis.standard r) (k : ℕ)
    (P : PreprocessedPIRScheme n s) : ¬ ClientLengthsWithin p k P 0 := by
  intro h
  obtain ⟨_, m, ⟨_, m', _, _, _, _, _, rfl⟩, hm⟩ := runsWithin_iff.1 h () (logWidth k n) le_rfl
  omega

/-! ### The order of the lengths lists, and two servers -/

/-- A two-server scheme with seed `n`, query lengths `2, 3`, answer lengths `4, 5` and stored
lengths `6, 7`; for `n ≥ 8` its lengths all differ. Its maps are constant. -/
def asymScheme (n : ℕ) : PreprocessedPIRScheme n 2 where
  slen := n
  qlen := ![2, 3]
  alen := ![4, 5]
  dlen := ![6, 7]
  prep _ _ := 0
  query _ _ _ := 0
  answer _ _ _ := 0
  reconstruct _ _ _ := 0

/-- The order of `schemeLengths`: the seed length, the query lengths, the answer lengths, then the
stored lengths, each server by server. -/
example (n : ℕ) : schemeLengths (asymScheme n) = [n, 2, 3, 4, 5, 6, 7] := by
  simp [schemeLengths, clientLengths, asymScheme, List.ofFn_succ]

/-- The order of `clientLengths`: the seed length, the query lengths, then the answer lengths. -/
example (n : ℕ) : clientLengths (asymScheme n) = [n, 2, 3, 4, 5] := by
  simp [clientLengths, asymScheme, List.ofFn_succ]

/-- Writes `h` at address `0`, the address held in register `1`. -/
def headerCode (h : ℕ) : Code Basis.standard 2 := .seq (.op (.const 0 h)) (.op (.store 1 0))

/-- Writes `j` at address `j`. -/
def stampCode (j : ℕ) : Code Basis.standard 2 := .seq (.op (.const 0 j)) (.op (.store 0 0))

/-- `headerCode h` stores `h` at the address held in register `1`, through register `0`. -/
theorem headerCode_exec {w h : ℕ} {x : Data 2} (hx : x.regs 1 = 0) (hh : Fits w h) :
    Exec w (headerCode h) x ((x.set 0 h).write 0 h) 2 := by
  have := Exec.seq (Exec.const (B := Basis.standard) (d := 0) (x := x) hh)
    (Exec.store (B := Basis.standard) (a := 1) (s := 0))
  simpa [hx, headerCode] using this

/-- `stampCode j` stores `j` at address `j`, through register `0`. -/
theorem stampCode_exec {w j : ℕ} {x : Data 2} (hj : Fits w j) :
    Exec w (stampCode j) x ((x.set 0 j).write j j) 2 := by
  have := Exec.seq (Exec.const (B := Basis.standard) (d := 0) (x := x) hj)
    (Exec.store (B := Basis.standard) (a := 0) (s := 0))
  simpa [stampCode] using this

/-- Writes the list `[n, 2, 3, 4, 5, 6, 7]` at address `0`: the length `7` at address `0`, and
`j` at address `j` for `2 ≤ j ≤ 7`; address `1` keeps the input `n`. -/
def lengthsCode : Code Basis.standard 2 :=
  .seq (headerCode 7) <| .seq (stampCode 2) <| .seq (stampCode 3) <| .seq (stampCode 4) <|
    .seq (stampCode 5) <| .seq (stampCode 6) (stampCode 7)

/-- Writes the list `[n, 2, 3, 4, 5]` at address `0`. -/
def clientLengthsCode : Code Basis.standard 2 :=
  .seq (headerCode 5) <| .seq (stampCode 2) <| .seq (stampCode 3) <| .seq (stampCode 4)
    (stampCode 5)

/-- The input `[n]` fits at every admitted word length, for `k ≥ 1`. -/
theorem inputFits_n {k n W : ℕ} (hk : 1 ≤ k) (hW : logWidth k n ≤ W) : InputFits W [n] := by
  have hW' : Nat.log 2 n + 1 ≤ W := le_trans (by simp [logWidth]; nlinarith) hW
  have hn : n < 2 ^ W :=
    (Nat.lt_pow_succ_log_self one_lt_two n).trans_le (Nat.pow_le_pow_right two_pos hW')
  have h1 : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  simp [InputFits, Fits, hn, h1]

/-- Every value up to `7` fits at every admitted word length, for `k ≥ 3`. -/
theorem fits_le_seven {k n W v : ℕ} (hk : 3 ≤ k) (hW : logWidth k n ≤ W) (hv : v ≤ 7) :
    Fits W v := by
  have hW3 : 3 ≤ W := le_trans (by simp [logWidth]; nlinarith) hW
  unfold Fits
  calc v ≤ 7 := hv
    _ < 2 ^ 3 := by norm_num
    _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos hW3

/-- Positive `LengthsWithin` with two servers: a straight-line program writes `asymScheme n`'s
lengths `[n, 2, 3, 4, 5, 6, 7]` in `15` steps at `k = 3`. The check holds for every `n`, with `n`
symbolic, and `2, …, 7` differ, so a permutation of the fields, or of the servers within a field,
would fail it. -/
theorem asymScheme_lengthsWithin (n : ℕ) :
    LengthsWithin (lengthsCode.program 1) 3 (asymScheme n) 15 := by
  refine runsWithin_iff.2 fun _ W hW => ⟨inputFits_n (by norm_num) hW, ?_⟩
  have hf : ∀ v, v ≤ 7 → Fits W v := fun v hv => fits_le_seven le_rfl hW hv
  have he := Exec.seq (headerCode_exec (x := (Data.init [n] : Data 2)) rfl (hf 7 le_rfl)) <|
    Exec.seq (stampCode_exec (hf 2 (by norm_num))) <|
    Exec.seq (stampCode_exec (hf 3 (by norm_num))) <|
    Exec.seq (stampCode_exec (hf 4 (by norm_num))) <|
    Exec.seq (stampCode_exec (hf 5 (by norm_num))) <|
    Exec.seq (stampCode_exec (hf 6 (by norm_num))) (stampCode_exec (hf 7 le_rfl))
  have hl := he.executesList 1 (by simpa [outputList] using hf 7 le_rfl)
  refine ⟨_, ?_, le_rfl⟩
  convert hl using 1 <;> rfl

/-- Positive `ClientLengthsWithin` with two servers: `asymScheme n`'s client lengths
`[n, 2, 3, 4, 5]` in `11` steps at `k = 3`. -/
theorem asymScheme_clientLengthsWithin (n : ℕ) :
    ClientLengthsWithin (clientLengthsCode.program 1) 3 (asymScheme n) 11 := by
  refine runsWithin_iff.2 fun _ W hW => ⟨inputFits_n (by norm_num) hW, ?_⟩
  have hf : ∀ v, v ≤ 7 → Fits W v := fun v hv => fits_le_seven le_rfl hW hv
  have he :=
    Exec.seq (headerCode_exec (x := (Data.init [n] : Data 2)) rfl (hf 5 (by norm_num))) <|
    Exec.seq (stampCode_exec (hf 2 (by norm_num))) <|
    Exec.seq (stampCode_exec (hf 3 (by norm_num))) <|
    Exec.seq (stampCode_exec (hf 4 (by norm_num))) (stampCode_exec (hf 5 (by norm_num)))
  have hl := he.executesList 1 (by simpa [outputList] using hf 5 (by norm_num))
  refine ⟨_, ?_, le_rfl⟩
  convert hl using 1 <;> rfl

/-! ### The client's programs and its lengths -/

theorem packAll_two {W : ℕ} {len : Fin 2 → ℕ} (x : (b : Fin 2) → Bits (len b)) :
    packAll W x = pack W (x 0) ++ pack W (x 1) := by
  simp [packAll, List.finRange_succ]

/-- Sufficiency, for two servers: the client-lengths program and the client's two programs
together fix the client. Two schemes that pass `ClientLengthsWithin`, `ClientQueryWithin` and
`ClientReconstructWithin` with the same three programs, at any word-length constants, have the
same seed, query and answer lengths, the same query map and the same reconstruction. So where a
statement fixes these programs before `ε`, the client does not depend on `ε`. -/
theorem client_fixed {n r₁ r₂ r₃ : ℕ} {pL : Program Basis.standard r₁}
    {pQ : Program Basis.standard r₂} {pR : Program Basis.standard r₃}
    {k₁ k₂ k₃ k₁' k₂' k₃' T₁ T₂ T₃ T₁' T₂' T₃' : ℕ} (P Q : PreprocessedPIRScheme n 2)
    (hL : ClientLengthsWithin pL k₁ P T₁) (hL' : ClientLengthsWithin pL k₁' Q T₁')
    (hQ : ClientQueryWithin pQ k₂ P T₂) (hQ' : ClientQueryWithin pQ k₂' Q T₂')
    (hR : ClientReconstructWithin pR k₃ P T₃) (hR' : ClientReconstructWithin pR k₃' Q T₃') :
    P.slen = Q.slen ∧ P.qlen = Q.qlen ∧ P.alen = Q.alen ∧
      HEq P.query Q.query ∧ HEq P.reconstruct Q.reconstruct := by
  have hl := clientLengths_list_eq hL hL'
  obtain ⟨slen, dlen, qlen, alen, prep, query, answer, reconstruct⟩ := P
  obtain ⟨slen', dlen', qlen', alen', prep', query', answer', reconstruct'⟩ := Q
  simp only [clientLengths, List.cons.injEq] at hl
  obtain ⟨h1, h2⟩ := hl
  obtain ⟨h2', h3⟩ := List.append_inj h2 (by simp)
  have hq := List.ofFn_injective h2'
  have ha := List.ofFn_injective h3
  subst h1 hq ha
  refine ⟨rfl, rfl, rfl, heq_of_eq ?_, heq_of_eq ?_⟩
  · funext i ω
    show query i ω = query' i ω
    have hW1 : 1 ≤ max 1 (max (logWidth k₂ n) (logWidth k₂' n)) := le_max_left _ _
    have hWa : logWidth k₂ n ≤ max 1 (max (logWidth k₂ n) (logWidth k₂' n)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hWb : logWidth k₂' n ≤ max 1 (max (logWidth k₂ n) (logWidth k₂' n)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    obtain ⟨-, m, hm, -⟩ := runsWithin_iff.1 hQ (i, ω) _ hWa
    obtain ⟨-, m', hm', -⟩ := runsWithin_iff.1 hQ' (i, ω) _ hWb
    have he : packAll _ (query i ω) = packAll _ (query' i ω) := (executesList_unique hm hm').1
    simp only [packAll_two] at he
    obtain ⟨e0, e1⟩ := List.append_inj he (by simp [pack])
    funext b
    fin_cases b
    · show query i ω 0 = query' i ω 0
      rw [← unpack_pack hW1 (query i ω 0), ← unpack_pack hW1 (query' i ω 0)]
      exact congrArg _ e0
    · show query i ω 1 = query' i ω 1
      rw [← unpack_pack hW1 (query i ω 1), ← unpack_pack hW1 (query' i ω 1)]
      exact congrArg _ e1
  · funext i ω ans
    show reconstruct i ω ans = reconstruct' i ω ans
    obtain ⟨-, m, hm, -⟩ :=
      runsWithin_iff.1 hR (i, ω, ans) (max (logWidth k₃ n) (logWidth k₃' n)) (le_max_left _ _)
    obtain ⟨-, m', hm', -⟩ :=
      runsWithin_iff.1 hR' (i, ω, ans) (max (logWidth k₃ n) (logWidth k₃' n)) (le_max_right _ _)
    have he : [(reconstruct i ω ans).val] = [(reconstruct' i ω ans).val] :=
      (executesList_unique hm hm').1
    simp only [List.cons.injEq, and_true] at he
    exact ZMod.val_injective 2 he

/-- One zero query bit, to server `0`. -/
def m2A (n : ℕ) : PreprocessedPIRScheme n 2 where
  slen := 0
  dlen _ := 0
  qlen := ![1, 0]
  alen _ := 0
  prep _ _ := 0
  query _ _ _ := 0
  answer _ _ _ := 0
  reconstruct _ _ _ := 0

/-- One zero query bit, to server `1`. -/
def m2B (n : ℕ) : PreprocessedPIRScheme n 2 where
  slen := 0
  dlen _ := 0
  qlen := ![0, 1]
  alen _ := 0
  prep _ _ := 0
  query _ _ _ := 0
  answer _ _ _ := 0
  reconstruct _ _ _ := 0

/-- Writes `1` at address `0` and `0` at address `1`: the list `[0]` at address `0`. -/
def m2Code : Code Basis.standard 2 :=
  .seq (.op (.const 0 1)) (.seq (.op (.store 1 0)) (.op (.store 0 1)))

theorem zero_bits_one : (0 : Bits 1) = ![0] := by funext j; fin_cases j; rfl

theorem m2A_packAll {n W : ℕ} (hW : 1 ≤ W) (i : Fin n) (ω : Bits (m2A n).slen) :
    packAll W ((m2A n).query i ω) = [0] := by
  rw [packAll_two]
  show pack W (0 : Bits 1) ++ pack W (0 : Bits 0) = [0]
  rw [pack_bits_zero hW, zero_bits_one, r2c_pack_one hW]
  rfl

theorem m2B_packAll {n W : ℕ} (hW : 1 ≤ W) (i : Fin n) (ω : Bits (m2B n).slen) :
    packAll W ((m2B n).query i ω) = [0] := by
  rw [packAll_two]
  show pack W (0 : Bits 0) ++ pack W (0 : Bits 1) = [0]
  rw [pack_bits_zero hW, zero_bits_one, r2c_pack_one hW]
  rfl

theorem m2Code_exec {W : ℕ} (hW : 1 ≤ W) (input : List ℕ) :
    ExecutesList W (m2Code.program 1) ⟨0, (Data.init input : Data 2)⟩ [0] 4 := by
  have h1 : Fits W 1 := fits_one (by omega)
  have he := Exec.seq (Exec.const (B := Basis.standard) (d := 0)
      (x := (Data.init input : Data 2)) h1)
    (Exec.seq (Exec.store (B := Basis.standard) (a := 1) (s := 0))
      (Exec.store (B := Basis.standard) (a := 0) (s := 1)))
  have hl :=
    he.executesList 1 (by simpa [outputList, Data.write, Data.set, Function.update] using h1)
  convert hl using 1 <;> rfl

theorem m2A_clientQueryWithin (n : ℕ) : ClientQueryWithin (m2Code.program 1) 2 (m2A n) 4 := by
  refine runsWithin_iff.2 fun a W hW => ⟨queryInput_fits _ (by simp [m2A]) hW a, 4, ?_, le_rfl⟩
  have hW1 : 1 ≤ W := by have := two_le_of_logWidth hW; omega
  rw [m2A_packAll hW1]
  exact m2Code_exec hW1 _

theorem m2B_clientQueryWithin (n : ℕ) : ClientQueryWithin (m2Code.program 1) 2 (m2B n) 4 := by
  refine runsWithin_iff.2 fun a W hW => ⟨queryInput_fits _ (by simp [m2B]) hW a, 4, ?_, le_rfl⟩
  have hW1 : 1 ≤ W := by have := two_le_of_logWidth hW; omega
  rw [m2B_packAll hW1]
  exact m2Code_exec hW1 _

/-- Necessity: the client's programs alone do not fix how many bits each server receives. One
query program passes `ClientQueryWithin` for two schemes whose one-bit query goes to different
servers, because the packed queries are concatenated without boundaries. A statement that fixes
the client's programs before `ε` therefore also fixes a client-lengths program
(`ClientLengthsWithin`), which `client_fixed` shows is enough. -/
example (n : ℕ) : (m2A n).qlen ≠ (m2B n).qlen ∧
    ClientQueryWithin (m2Code.program 1) 2 (m2A n) 4 ∧
    ClientQueryWithin (m2Code.program 1) 2 (m2B n) 4 := by
  refine ⟨fun h => ?_, m2A_clientQueryWithin n, m2B_clientQueryWithin n⟩
  have := congrFun h 0
  simp [m2A, m2B] at this

end WordRAM.Sanity

end DesignPIR
