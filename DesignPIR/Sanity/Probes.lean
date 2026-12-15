import DesignPIR.Defs.Probes
import DesignPIR.Statements.Depir
import DesignPIR.Lib.CodeCors.Bounds

/-! Sanity checks for preprocessing, ordered probes, and fixed XOR circuits. -/

namespace DesignPIR.Sanity

private def reversedRead : PreprocessedPIRScheme 4 2 where
  slen := 1
  dlen _ := 4
  qlen _ := 1
  alen _ := 4
  prep _ x j := x j.rev
  query _ ω _ := ω
  answer _ stored _ := stored
  reconstruct i _ ans := ans 0 i.rev

/-- The underlying scheme retains the bit seed in both the state and the queries. -/
example : (reversedRead.toPIRScheme.query 2 (1 : Bits 1)).1 = ((2 : Fin 4), (1 : Bits 1)) ∧
    (reversedRead.toPIRScheme.query 2 (1 : Bits 1)).2 0 = (1 : Bits 1) := ⟨rfl, rfl⟩

/-- For an asymmetric database, the composed answer differs from a direct read of the database. -/
example : let x : Bits 4 := fun i => if i = 0 then 1 else 0
    reversedRead.toPIRScheme.answer 0 x (0 : Bits 1) (0 : Fin 4) ≠ x 0 := by
  change (0 : F2) ≠ 1
  decide

private theorem reversedRead_correct : reversedRead.toPIRScheme.Correct (pirTask 4) := by
  intro x i ω
  change x (Fin.rev (Fin.rev i)) = x i
  rw [Fin.rev_rev]

private theorem reversedRead_private (t : ℕ) : reversedRead.toPIRScheme.TPrivate t := by
  intro K hK i i' v
  rfl

/-- Each server returns the stored string by reading it in address order. -/
example (b : Fin 2) : ReadsOnly (reversedRead.prep b) (reversedRead.toPIRScheme.answer b) :=
  ⟨fun _ i => i, fun _ _ => rfl⟩

/-- A raw-probe tuple can permute and repeat stored positions. -/
example : ReadsOnly (id : Bits 2 → Bits 2) (fun x (_ : Bits 0) => ![x 1, x 0, x 1]) := by
  refine ⟨fun _ => ![1, 0, 1], fun x q => ?_⟩
  funext i
  fin_cases i <;> rfl

private def queryAddresses (q : Bits 1) : Fin 2 → Fin 3 := ![0, if q 0 = 0 then 1 else 2]

/-- The second read position can vary with the query. -/
example : ReadsOnly (id : Bits 3 → Bits 3)
    (fun x (q : Bits 1) => ![x 0, x (if q 0 = 0 then 1 else 2)]) := by
  refine ⟨queryAddresses, fun x q => ?_⟩
  funext i
  fin_cases i <;> rfl

/-- One XOR gate combines the two addressed bits. For database `(1, 0, 1)`, changing the
query changes the parity from `1` to `0`. -/
example : ReadsWithXor (id : Bits 3 → Bits 3)
    (fun x (q : Bits 1) (_ : Fin 1) => x 0 + x (if q 0 = 0 then 1 else 2)) 2 1 := by
  refine ⟨queryAddresses, ⟨fun _ => (.inl 0, .inl 1), fun _ => some (.inr 0)⟩, ?_⟩
  intro x q
  funext i
  simp [XorCircuit.eval, XorCircuit.gateValue, queryAddresses]

/-- Two stored ones cannot be combined into their parity with a direct read. -/
example : ¬ ReadsOnly (id : Bits 2 → Bits 2)
    (fun x (_ : Bits 0) (_ : Fin 1) => x 0 + x 1) := by
  rintro ⟨addr, h⟩
  have hBit := congrFun (h (1 : Bits 2) 0) 0
  change (1 : F2) + 1 = 1 at hBit
  exact (by decide : ¬ ((1 : F2) + 1 = 1)) hBit

private def twoGateCircuit : XorCircuit 3 2 4 where
  gateInputs i :=
    if h : i.val = 0 then (.inl 0, .inl 1)
    else (.inr ⟨0, Nat.pos_of_ne_zero h⟩, .inl 2)
  outputs := ![some (.inr 0), some (.inr 1), some (.inl 2), none]

/-- The second gate adds the third input to the first gate's value. Outputs can also be
directly wired to an input or to zero. -/
example : twoGateCircuit.eval ![1, 0, 1] = ![1, 0, 1, 0] := by
  funext i
  fin_cases i <;> simp [XorCircuit.eval, XorCircuit.gateValue, twoGateCircuit]
  decide

/-- Two ones at the first gate cancel, so treating that gate as Boolean OR changes the result. -/
example : twoGateCircuit.gateValue ![1, 1, 0] 0 ≠ 1 := by
  rw [XorCircuit.gateValue]
  change (1 : F2) + 1 ≠ 1
  decide

private theorem reversedRead_xor (b : Fin 2) :
    ReadsWithXor (reversedRead.prep b) (reversedRead.toPIRScheme.answer b) 4 0 := by
  refine ⟨fun _ i => i, ⟨fun i => i.elim0, fun i => some (.inl i)⟩, ?_⟩
  intro x q
  rfl

/-- With one stored position, every query reads the same bit tuple. Gating that stored bit
by a query bit would require a query-dependent circuit. -/
example (p g : ℕ) : ¬ ReadsWithXor (id : Bits 1 → Bits 1)
    (fun x (q : Bits 1) i => q i * x i) p g := by
  rintro ⟨addr, C, h⟩
  have h₀ : (fun _ : Fin 1 => (0 : F2)) = C.eval (fun _ => 1) := by simpa using h 1 0
  have h₁ : (fun _ : Fin 1 => (1 : F2)) = C.eval (fun _ => 1) := by simpa using h 1 1
  have hBit : (0 : F2) = 1 := congrFun (h₀.trans h₁.symm) 0
  exact (by decide : (0 : F2) ≠ 1) hBit

private theorem logTwo_four : Real.logb 2 4 = 2 := by
  have h₂ : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, h₂]
  norm_num

private theorem loglog_four : loglog 4 = 1 := by
  simp [loglog, logTwo_four]

private theorem reversedRead_comm : reversedRead.toPIRScheme.comm = 10 := by decide

private theorem reversedRead_costs (b : Fin 2) :
    (reversedRead.dlen b : ℝ) ≤ 1 * (4 : ℝ) ^ (1 : ℝ) ∧
    ∃ p g : ℕ, (p : ℝ) ≤ 1 * (4 : ℝ) ^ (1 : ℝ) ∧ (g : ℝ) ≤ 1 * (4 : ℝ) ^ (1 : ℝ) ∧
      ReadsWithXor (reversedRead.prep b) (reversedRead.toPIRScheme.answer b) p g := by
  refine ⟨?_, 4, 0, ?_, ?_, reversedRead_xor b⟩ <;> norm_num [reversedRead]

/-- The per-server communication bound allows five bits at each server with `C = 3`. -/
example : reversedRead.DepirTwoConclusion 1 1 3 1 1 := by
  refine ⟨reversedRead_correct, reversedRead_private 1, fun b => ⟨?_, reversedRead_costs b⟩⟩
  change (5 : ℝ) ≤ (2 : ℝ) ^ (3 * loglog 4 ^ 3)
  norm_num [loglog_four]

example : ¬ reversedRead.DepirTwoConclusion 1 1 2 1 1 := by
  intro h
  have hComm := (h.2.2 0).1
  norm_num [reversedRead, loglog_four] at hComm

/-- The two-server case of the `t`-private conclusion counts both servers' communication. -/
example : reversedRead.DepirTConclusion (t := 1) 1 1 4 1 1 := by
  refine ⟨reversedRead_correct, reversedRead_private 1, ?_, reversedRead_costs⟩
  norm_num [reversedRead_comm, loglog_four]

example : ¬ reversedRead.DepirTConclusion (t := 1) 1 1 3 1 1 := by
  intro h
  have hComm := h.2.2.1
  norm_num [reversedRead_comm, loglog_four] at hComm

private def fullRead16 : PreprocessedPIRScheme 16 3 where
  slen := 0
  dlen _ := 16
  qlen _ := 0
  alen _ := 16
  prep _ := id
  query _ _ _ := 0
  answer _ x _ := x
  reconstruct i _ ans := ans 0 i

/-- With `t = 2` the communication power is five. At `n = 16` and `C = 1/4`, the
48-bit scheme fits the 256-bit budget. Using a floor logarithm gives a budget of four
bits, and using exponent `2*r` gives a budget of sixteen bits. -/
example : fullRead16.DepirTConclusion (t := 2) 1 1 (1 / 4) 1 1 := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, fun b => ?_⟩
  · have h₁₆ : Real.logb 2 16 = 4 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hLog : loglog 16 = 2 := by
      change Real.logb 2 (Real.logb 2 16) = 2
      rw [h₁₆, logTwo_four]
    have hComm : fullRead16.toPIRScheme.comm = 48 := by decide
    have hPower : 2 * Nat.clog 2 (2 + 1) + 1 = 5 := by decide
    rw [hComm, hLog, hPower]
    norm_num
  · refine ⟨?_, 16, 0, ?_, ?_, fun _ i => i, ⟨fun i => i.elim0, fun i => some (.inl i)⟩,
      fun _ _ => rfl⟩ <;> norm_num [fullRead16]

example : reversedRead.IntroDepirConclusion 1 4 1 := by
  refine ⟨reversedRead_correct, reversedRead_private 1, ?_, fun b => (reversedRead_costs b).1⟩
  norm_num [reversedRead_comm, loglog_four]

example : ¬ reversedRead.IntroDepirConclusion 1 4 0 := by
  intro h
  have hStorage := h.2.2.2 0
  norm_num [reversedRead] at hStorage

/-! ## Probe counts, gate budgets, and the introduction's form

Probe counts may exceed answer lengths; parity of three bits needs three probes and two gates; a
scheme storing differences meets the two-server conclusion but fails it when the budget is below its
probe count; and the two-server conclusion implies the introduction's. -/

/-! ### More probes than answer bits -/

/-- An XOR of three stored bits is read with `3` probes and `2` gates, for `1` answer bit. -/
example : ReadsWithXor (id : Bits 3 → Bits 3)
    (fun x (_ : Bits 0) (_ : Fin 1) => x 0 + x 1 + x 2) 3 2 := by
  refine ⟨fun _ => id, ⟨fun i => if h : i.val = 0 then (.inl 0, .inl 1)
    else (.inr ⟨0, by omega⟩, .inl 2), fun _ => some (.inr 1)⟩, ?_⟩
  intro x q
  funext o
  simp [XorCircuit.eval, XorCircuit.gateValue]

/-- Probe budget: with fewer than `3` probes, the XOR of three stored bits cannot be read. -/
theorem not_readsWithXor_parity3 {p g : ℕ} (hp : p < 3) :
    ¬ ReadsWithXor (id : Bits 3 → Bits 3)
      (fun x (_ : Bits 0) (_ : Fin 1) => x 0 + x 1 + x 2) p g := by
  rintro ⟨addr, C, h⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, ∀ i, addr 0 i ≠ j := by
    by_contra hcon
    simp only [not_exists, not_forall, ne_eq, not_not] at hcon
    have := Fintype.card_le_of_surjective (addr 0) hcon
    simp at this
    omega
  have h0 := congrFun (h 0 0) 0
  have h1 := congrFun (h (Pi.single j 1) 0) 0
  have hsame : (fun i => id (Pi.single j 1 : Bits 3) (addr 0 i)) =
      fun i => id (0 : Bits 3) (addr 0 i) := by
    funext i
    exact Pi.single_eq_of_ne (hj i) _
  rw [hsame, ← h0] at h1
  fin_cases j <;> simp at h1

/-- Gate budget: with one gate, the XOR of three stored bits cannot be read, whatever `p`. -/
theorem not_readsWithXor_parity3_oneGate {p : ℕ} :
    ¬ ReadsWithXor (id : Bits 3 → Bits 3)
      (fun x (_ : Bits 0) (_ : Fin 1) => x 0 + x 1 + x 2) p 1 := by
  rintro ⟨addr, C, h⟩
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin 3, ∀ x : Bits 3, x u = 0 → x v = 0 →
      C.eval (fun i => id x (addr 0 i)) 0 = 0 := by
    rcases hout : C.outputs 0 with _ | c | ⟨c, hc⟩
    · exact ⟨0, 0, fun x _ _ => by simp only [XorCircuit.eval, hout]⟩
    · exact ⟨addr 0 c, addr 0 c, fun x hu _ => by simp only [XorCircuit.eval, hout, id, hu]⟩
    · obtain rfl : c = 0 := by omega
      rcases hg : C.gateInputs ⟨0, hc⟩ with ⟨a | ⟨_, ha⟩, b | ⟨_, hb⟩⟩
      · refine ⟨addr 0 a, addr 0 b, fun x hu hv => ?_⟩
        simp only [XorCircuit.eval, hout]
        rw [XorCircuit.gateValue]
        simp only [hg, id, hu, hv, add_zero]
      all_goals first | exact (Nat.not_lt_zero _ ha).elim | exact (Nat.not_lt_zero _ hb).elim
  obtain ⟨k, hku, hkv⟩ : ∃ k : Fin 3, k ≠ u ∧ k ≠ v := by
    fin_cases u <;> fin_cases v <;> decide
  have h1 := congrFun (h (Pi.single k 1) 0) 0
  rw [huv _ (Pi.single_eq_of_ne' hku _) (Pi.single_eq_of_ne' hkv _)] at h1
  fin_cases k <;> simp at h1

/-! ### A scheme whose probe count is not its answer length -/

/-- Both servers store `(x₀, x₀ + x₁, x₁ + x₂, x₂ + x₃)`; server `b` returns `x₂ᵦ, x₂ᵦ₊₁`. -/
def diffScheme : PreprocessedPIRScheme 4 2 where
  slen := 0
  dlen _ := 4
  qlen _ := 0
  alen _ := 2
  prep _ x := ![x 0, x 0 + x 1, x 1 + x 2, x 2 + x 3]
  query _ _ _ := 0
  answer b y _ := if b = 0 then ![y 0, y 0 + y 1] else ![y 0 + y 1 + y 2, y 0 + y 1 + y 2 + y 3]
  reconstruct i _ ans := if h : i.val < 2 then ans 0 ⟨i.val, h⟩ else ans 1 ⟨i.val - 2, by omega⟩

/-- `diffScheme` is correct: the sums of differences telescope. -/
theorem diffScheme_correct : diffScheme.toPIRScheme.Correct (pirTask 4) := by
  intro x i ω
  fin_cases i <;>
    simp [PreprocessedPIRScheme.toPIRScheme, diffScheme, pirTask, CharTwo.add_cancel_left]

/-- Server `1` of `diffScheme` reads its two answer bits with `4` probes and `3` gates. -/
def diffCircuit : XorCircuit 4 3 2 where
  gateInputs
    | ⟨0, _⟩ => (.inl 0, .inl 1)
    | ⟨1, _⟩ => (.inr ⟨0, by simp⟩, .inl 2)
    | ⟨2, _⟩ => (.inr ⟨1, by simp⟩, .inl 3)
  outputs := ![some (.inr 1), some (.inr 2)]

/-- Server `0` of `diffScheme` reads with `2` probes and `1` gate, server `1` with `4` and `3`. -/
theorem diffScheme_reads (b : Fin 2) :
    ReadsWithXor (diffScheme.prep b) (diffScheme.toPIRScheme.answer b)
      (if b = 0 then 2 else 4) (if b = 0 then 1 else 3) := by
  fin_cases b
  · refine ⟨fun _ => ![(0 : Fin 4), (1 : Fin 4)],
      ⟨fun _ => (.inl 0, .inl 1), ![some (.inl 0), some (.inr 0)]⟩, ?_⟩
    intro x q
    funext o
    fin_cases o <;>
      simp [XorCircuit.eval, XorCircuit.gateValue, PreprocessedPIRScheme.toPIRScheme, diffScheme]
  · refine ⟨fun _ => id, diffCircuit, ?_⟩
    intro x q
    funext o
    fin_cases o <;>
      simp [XorCircuit.eval, XorCircuit.gateValue, PreprocessedPIRScheme.toPIRScheme,
        diffScheme, diffCircuit]

/-- `diffScheme` meets `DepirTwoConclusion` with budget `4`; server `1` has `p = 4 ≠ alen = 2`. -/
example : diffScheme.DepirTwoConclusion 1 1 1 1 1 := by
  refine ⟨diffScheme_correct, fun K _ i i' v => rfl, fun b => ⟨?_, ?_, ?_⟩⟩
  · have hL : 1 ≤ loglog 4 ^ 3 := one_le_pow₀ (Lib.CodeCors.one_le_loglog le_rfl)
    calc ((diffScheme.qlen b + diffScheme.alen b : ℕ) : ℝ) = (2 : ℝ) ^ (1 : ℝ) := by
          simp [diffScheme]
      _ ≤ (2 : ℝ) ^ (1 * loglog 4 ^ 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · simp [diffScheme]
  · refine ⟨if b = 0 then 2 else 4, if b = 0 then 1 else 3, ?_, ?_, diffScheme_reads b⟩ <;>
      fin_cases b <;> norm_num

/-- `diffScheme` fails `DepirTwoConclusion` when the budget `Kanswer · 4^ε` is below `4`. -/
theorem diffScheme_not_conclusion {α ε C Ks Ka : ℝ} (hK : Ka * (4 : ℝ) ^ ε < 4) :
    ¬ diffScheme.DepirTwoConclusion α ε C Ks Ka := by
  rintro ⟨_, _, hb⟩
  obtain ⟨_, _, p, g, hp, _, addr, C', hread⟩ := hb 1
  have hp4 : p < 4 := by
    have : (p : ℝ) < 4 := lt_of_le_of_lt (by simpa using hp) hK
    exact_mod_cast this
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, ∀ i, addr 0 i ≠ j := by
    by_contra hcon
    simp only [not_exists, not_forall, not_not] at hcon
    have := Fintype.card_le_of_surjective (addr 0) hcon
    simp [diffScheme] at this
    omega
  let x' : Bits 4 := fun k => if j ≤ k then 1 else 0
  have hprep : ∀ k : Fin 4, k ≠ j → diffScheme.prep 1 x' k = 0 := by
    intro k hk
    fin_cases j <;> fin_cases k <;> simp_all [diffScheme, x'] <;> decide
  have hz : diffScheme.prep 1 0 = 0 := by
    funext k
    fin_cases k <;> simp [diffScheme]
  have h1 := congrFun (hread x' 0) (1 : Fin 2)
  have h0 := congrFun (hread 0 0) (1 : Fin 2)
  have hsame : (fun i => diffScheme.prep 1 x' (addr 0 i)) =
      fun i => diffScheme.prep 1 0 (addr 0 i) := by
    funext i
    rw [hprep _ (hj i), hz]
    rfl
  rw [hsame, ← h0] at h1
  fin_cases j <;> simp [PreprocessedPIRScheme.toPIRScheme, diffScheme, x'] at h1 <;>
    revert h1 <;> decide

/-- A budget of `2` fails, though no answer is longer than `2`: probes, not `alen`, are bounded. -/
example : ¬ diffScheme.DepirTwoConclusion 1 1 1 1 (1 / 2) :=
  diffScheme_not_conclusion (by norm_num)

/-! ### From `thm:depir-two` to `thm:intro-depir` -/

/-- At `n ≥ 4`, `DepirTwoConclusion` with `C` gives `IntroDepirConclusion` with `C + 1`. -/
theorem depirTwo_to_intro {n : ℕ} (hn : 4 ≤ n) {P : PreprocessedPIRScheme n 2}
    {α ε C Ks Ka : ℝ} (h : P.DepirTwoConclusion α ε C Ks Ka) :
    P.IntroDepirConclusion α (C + 1) Ks := by
  -- `comm ≤ 2 · 2^{C L³} = 2^{C L³ + 1} ≤ 2^{(C + 1) L³}`, as `L = log₂ log₂ n ≥ 1`.
  obtain ⟨hc, hpriv, hb⟩ := h
  refine ⟨hc, hpriv, ?_, fun b => (hb b).2.1⟩
  have hL : 1 ≤ loglog n ^ 3 := one_le_pow₀ (Lib.CodeCors.one_le_loglog hn)
  have hcomm : (P.toPIRScheme.comm : ℝ) =
      ((P.qlen 0 + P.alen 0 : ℕ) : ℝ) + ((P.qlen 1 + P.alen 1 : ℕ) : ℝ) := by
    simp [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, Fin.sum_univ_two]
  rw [hcomm]
  calc _ ≤ (2 : ℝ) ^ (C * loglog n ^ 3) + (2 : ℝ) ^ (C * loglog n ^ 3) :=
        add_le_add (hb 0).1 (hb 1).1
    _ = (2 : ℝ) ^ (C * loglog n ^ 3 + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring
    _ ≤ (2 : ℝ) ^ ((C + 1) * loglog n ^ 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)

/-- The per-server communication bound gives the introductory total bound for a common
preprocessed string. -/
theorem common_depir_two_to_intro {n : ℕ} (hn : 4 ≤ n) {P : CommonPreprocessedPIRScheme n 2}
    {α ε C Ks Ka : ℝ} (h : P.DepirTwoConclusion α ε C Ks Ka) :
    P.IntroDepirConclusion α (C + 1) Ks := by
  obtain ⟨hc, hp, hstore, hb⟩ := h
  have hTwo : P.toPreprocessedPIRScheme.DepirTwoConclusion α ε C Ks Ka :=
    ⟨hc, hp, fun b => ⟨(hb b).1, hstore, (hb b).2⟩⟩
  obtain ⟨hc, hp, hcomm, hstore⟩ := depirTwo_to_intro hn hTwo
  exact ⟨hc, hp, hcomm, hstore 0⟩

/-- The statement of `thm:depir-two` implies that of `thm:intro-depir` (`Ccomm + 1`, `n₀ ⊔ 4`). -/
theorem depirTwo_implies_intro :
    Statements.thm_depir_two_probes → Statements.thm_intro_depir_probes := by
  rintro ⟨Cα, C, h⟩
  refine ⟨Cα, C + 1, fun ε hε hε1 => ?_⟩
  obtain ⟨α, Ks, Ka, n₀, hα, hn₀, hP⟩ := h ε hε hε1
  refine ⟨α, Ks, max n₀ 4, hα, le_max_of_le_left hn₀, fun n hn => ?_⟩
  obtain ⟨P, hP'⟩ := hP n (le_of_max_le_left hn)
  exact ⟨P, common_depir_two_to_intro (le_of_max_le_right hn) hP'⟩

/-! ## The gate clause, and the conclusion at `t + 1` servers

A scheme whose budget covers its probes but not its gates fails `DepirTwoConclusion`, and the probe
and gate clauses of `DepirTConclusion` are exercised at `t = 1`. -/

/-- The four sums `y₀+y₁, y₀+y₂, y₁+y₂, y₀+y₁+y₂` of three stored bits. -/
def r2cGateSums (y : Bits 4) : Bits 4 := ![y 0 + y 1, y 0 + y 2, y 1 + y 2, y 0 + y 1 + y 2]

/-- Server `0` returns the four sums, server `1` returns `y₃`; both store `x`. -/
def r2cGateScheme : PreprocessedPIRScheme 4 2 where
  slen := 0
  dlen _ := 4
  qlen _ := 0
  alen _ := 4
  prep _ x := x
  query _ _ _ := 0
  answer b y _ := if b = 0 then r2cGateSums y else ![y 3, 0, 0, 0]
  reconstruct i _ ans := ![ans 0 3 + ans 0 2, ans 0 3 + ans 0 1, ans 0 3 + ans 0 0, ans 1 0] i

theorem r2c_gateScheme_correct : r2cGateScheme.toPIRScheme.Correct (pirTask 4) := by
  intro x i ω
  have key : ∀ a b c : F2, (a + b + c) + (b + c) = a ∧ (a + b + c) + (a + c) = b ∧
      (a + b + c) + (a + b) = c := by decide
  obtain ⟨k0, k1, k2⟩ := key (x 0) (x 1) (x 2)
  fin_cases i <;>
    simp [PreprocessedPIRScheme.toPIRScheme, r2cGateScheme, r2cGateSums, pirTask, k0, k1, k2]

/-- The four sums with `3` probes and `4` gates. -/
def r2cGateCircuit : XorCircuit 3 4 4 where
  gateInputs
    | ⟨0, _⟩ => (.inl 0, .inl 1)
    | ⟨1, _⟩ => (.inl 0, .inl 2)
    | ⟨2, _⟩ => (.inl 1, .inl 2)
    | ⟨3, _⟩ => (.inr ⟨0, by simp⟩, .inl 2)
  outputs := ![some (.inr 0), some (.inr 1), some (.inr 2), some (.inr 3)]

theorem r2c_gateScheme_reads (b : Fin 2) :
    ReadsWithXor (r2cGateScheme.prep b) (r2cGateScheme.toPIRScheme.answer b)
      (if b = 0 then 3 else 1) (if b = 0 then 4 else 0) := by
  fin_cases b
  · refine ⟨fun _ => ![(0 : Fin 4), (1 : Fin 4), (2 : Fin 4)], r2cGateCircuit, ?_⟩
    intro x q
    funext o
    fin_cases o <;>
      simp [XorCircuit.eval, XorCircuit.gateValue, PreprocessedPIRScheme.toPIRScheme,
        r2cGateScheme, r2cGateSums, r2cGateCircuit, add_assoc]
  · refine ⟨fun _ => ![(3 : Fin 4)], ⟨fun i => i.elim0, ![some (.inl 0), none, none, none]⟩, ?_⟩
    intro x q
    funext o
    fin_cases o <;>
      simp [XorCircuit.eval, PreprocessedPIRScheme.toPIRScheme, r2cGateScheme]

/-- Gate lower bound: whatever the probes, server `0` needs `4` gates, since its four outputs
are distinct sums of at least two stored bits, so each is a different gate. -/
theorem r2c_gateScheme_four_le_gates {p g : ℕ}
    (h : ReadsWithXor (r2cGateScheme.prep 0) (r2cGateScheme.toPIRScheme.answer 0) p g) :
    4 ≤ g := by
  obtain ⟨addr, C, hC⟩ := h
  have hans : ∀ x : Bits 4, r2cGateScheme.toPIRScheme.answer 0 x 0 = r2cGateSums x := by
    intro x; simp [PreprocessedPIRScheme.toPIRScheme, r2cGateScheme]
  have hne0 : ∀ o : Fin 4, ∃ x : Bits 4, r2cGateSums x o ≠ 0 := by decide
  have hnein : ∀ (o a : Fin 4), ∃ x : Bits 4, r2cGateSums x o ≠ x a := by decide
  have hdist : ∀ o o' : Fin 4, o ≠ o' → ∃ x : Bits 4, r2cGateSums x o ≠ r2cGateSums x o' := by
    decide
  have hev : ∀ (x : Bits 4) (o : Fin 4),
      r2cGateSums x o = C.eval (fun i => r2cGateScheme.prep 0 x (addr 0 i)) o := by
    intro x o
    rw [← hans x]
    exact congrFun (hC x 0) o
  have key : ∀ o : Fin 4, ∃ γ : Fin g, C.outputs o = some (.inr γ) := by
    intro o
    rcases hout : C.outputs o with _ | j | γ
    · obtain ⟨x, hx⟩ := hne0 o
      exact absurd (by rw [hev x o]; simp [XorCircuit.eval, hout]) hx
    · obtain ⟨x, hx⟩ := hnein o (addr 0 j)
      exact absurd (by rw [hev x o]; simp [XorCircuit.eval, hout, r2cGateScheme]) hx
    · exact ⟨γ, rfl⟩
  choose γ hγ using key
  have hinj : Function.Injective γ := by
    intro o o' he
    by_contra hne
    obtain ⟨x, hx⟩ := hdist o o' hne
    apply hx
    rw [hev x o, hev x o']
    simp [XorCircuit.eval, hγ, he]
  simpa using Fintype.card_le_of_injective γ hinj

private theorem r2c_four_rpow_half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- With budget `2 · 4^(1/2) = 4`, the scheme meets `DepirTwoConclusion` (`3` probes, `4` gates). -/
example : r2cGateScheme.DepirTwoConclusion 1 (1 / 2) 2 1 2 := by
  refine ⟨r2c_gateScheme_correct, fun K _ i i' v => rfl, fun b => ⟨?_, ?_, ?_⟩⟩
  · have hL : 1 ≤ loglog 4 ^ 3 := one_le_pow₀ (Lib.CodeCors.one_le_loglog le_rfl)
    calc ((r2cGateScheme.qlen b + r2cGateScheme.alen b : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by
          simp [r2cGateScheme]; norm_num
      _ ≤ (2 : ℝ) ^ (2 * loglog 4 ^ 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · simp [r2cGateScheme]
  · refine ⟨if b = 0 then 3 else 1, if b = 0 then 4 else 0, ?_, ?_, r2c_gateScheme_reads b⟩ <;>
      simp only [Nat.cast_ofNat, r2c_four_rpow_half] <;> fin_cases b <;> norm_num

/-- Any budget below the gate count `4` fails, whatever the probe budget. -/
theorem r2c_gateScheme_not_conclusion {α ε C Ks Ka : ℝ} (hK : Ka * (4 : ℝ) ^ ε < 4) :
    ¬ r2cGateScheme.DepirTwoConclusion α ε C Ks Ka := by
  rintro ⟨_, _, hb⟩
  obtain ⟨_, _, p, g, _, hg, hread⟩ := hb 0
  have h4 : (4 : ℝ) ≤ g := by exact_mod_cast r2c_gateScheme_four_le_gates hread
  have hg' : (g : ℝ) ≤ Ka * (4 : ℝ) ^ ε := by simpa using hg
  linarith

/-- Budget `(8/5) · 2 = 3.2` covers the `3` probes but not the `4` gates, so this fails only
through the gate clause (or through a gate bound with the wrong constant: here
`Kstorage · n^α = 4` would admit the gates). -/
example : ¬ r2cGateScheme.DepirTwoConclusion 1 (1 / 2) 2 1 (8 / 5) :=
  r2c_gateScheme_not_conclusion (by rw [r2c_four_rpow_half]; norm_num)

/-- At `t = 1`, `DepirTConclusion` implies `DepirTwoConclusion`: total communication bounds
each server's, and `2 ⌈log₂ 2⌉ + 1 = 3`. -/
theorem r2c_depirT_one_to_two {n : ℕ} {P : PreprocessedPIRScheme n 2} {α ε C Ks Ka : ℝ}
    (h : P.DepirTConclusion (t := 1) α ε C Ks Ka) : P.DepirTwoConclusion α ε C Ks Ka := by
  obtain ⟨hc, hp, hcomm, hb⟩ := h
  refine ⟨hc, hp, fun b => ⟨?_, hb b⟩⟩
  have hexp : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
  rw [hexp] at hcomm
  have hsum : (P.toPIRScheme.comm : ℝ) =
      ((P.qlen 0 + P.alen 0 : ℕ) : ℝ) + ((P.qlen 1 + P.alen 1 : ℕ) : ℝ) := by
    simp [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, Fin.sum_univ_two]
  rw [hsum] at hcomm
  fin_cases b
  · simp only [Fin.zero_eta] at hcomm ⊢
    have : (0 : ℝ) ≤ ((P.qlen 1 + P.alen 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · simp only [Fin.mk_one] at hcomm ⊢
    have : (0 : ℝ) ≤ ((P.qlen 0 + P.alen 0 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith

/-- `diffScheme` meets `DepirTConclusion` at `t = 1` with budget `4` (`p = 4 ≠ alen = 2`). -/
example : diffScheme.DepirTConclusion (t := 1) 1 1 2 1 1 := by
  refine ⟨diffScheme_correct, fun K _ i i' v => rfl, ?_, fun b => ⟨?_, ?_⟩⟩
  · have hexp : 2 * Nat.clog 2 (1 + 1) + 1 = 3 := by decide
    have hL : 1 ≤ loglog 4 ^ 3 := one_le_pow₀ (Lib.CodeCors.one_le_loglog le_rfl)
    have hcomm : diffScheme.toPIRScheme.comm = 4 := by decide
    rw [hexp, hcomm]
    calc ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * loglog 4 ^ 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · simp [diffScheme]
  · refine ⟨if b = 0 then 2 else 4, if b = 0 then 1 else 3, ?_, ?_, diffScheme_reads b⟩ <;>
      fin_cases b <;> norm_num

/-- The probe clause of `DepirTConclusion`: a budget below `diffScheme`'s `4` probes fails,
though no answer is longer than `2`. -/
example : ¬ diffScheme.DepirTConclusion (t := 1) 1 (1 / 2) 2 1 (7 / 4) := fun h =>
  diffScheme_not_conclusion (by rw [r2c_four_rpow_half]; norm_num) (r2c_depirT_one_to_two h)

/-- The gate clause of `DepirTConclusion`: budget `3.2` covers the probes, not the gates. -/
example : ¬ r2cGateScheme.DepirTConclusion (t := 1) 1 (1 / 2) 3 1 (8 / 5) := fun h =>
  r2c_gateScheme_not_conclusion (by rw [r2c_four_rpow_half]; norm_num) (r2c_depirT_one_to_two h)

end DesignPIR.Sanity
