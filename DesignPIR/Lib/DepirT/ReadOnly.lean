import DesignPIR.Defs.Probes

/-! Move the fixed XOR circuits from the servers to the client. -/

namespace DesignPIR.Lib.DepirT

/-- Each server returns its reads, and the client evaluates the original server circuits. -/
def probeOnly {n s : ℕ} (P : PreprocessedPIRScheme n s)
    (p g : Fin s → ℕ)
    (addr : (b : Fin s) → Bits (P.qlen b) → Fin (p b) → Fin (P.dlen b))
    (C : (b : Fin s) → XorCircuit (p b) (g b) (P.alen b)) : PreprocessedPIRScheme n s where
  slen := P.slen
  dlen := P.dlen
  qlen := P.qlen
  alen := p
  prep := P.prep
  query := P.query
  answer b stored q i := stored (addr b q i)
  reconstruct i ω ans := P.reconstruct i ω (fun b => (C b).eval (ans b))

/-- Correctness transfers from the original scheme when the addresses and circuits realize
its answers. -/
theorem probeOnly_correct {n s : ℕ} (P : PreprocessedPIRScheme n s)
    (p g : Fin s → ℕ)
    (addr : (b : Fin s) → Bits (P.qlen b) → Fin (p b) → Fin (P.dlen b))
    (C : (b : Fin s) → XorCircuit (p b) (g b) (P.alen b))
    (hcorrect : P.toPIRScheme.Correct (pirTask n))
    (hanswer : ∀ b db q, P.toPIRScheme.answer b db q =
      (C b).eval (fun i => P.prep b db (addr b q i))) :
    (probeOnly P p g addr C).toPIRScheme.Correct (pirTask n) := by
  intro db i ω
  change P.reconstruct i ω
    (fun b => (C b).eval (fun j => P.prep b db (addr b (P.query i ω b) j))) = _
  have h := hcorrect db i ω
  change P.reconstruct i ω (fun b => P.toPIRScheme.answer b db (P.query i ω b)) = _ at h
  rw [show (fun b => (C b).eval (fun j => P.prep b db (addr b (P.query i ω b) j))) =
    (fun b => P.toPIRScheme.answer b db (P.query i ω b)) from
    funext fun b => (hanswer b db (P.query i ω b)).symm]
  exact h

/-- The client sends exactly the original queries when it evaluates the XOR circuits itself. -/
theorem probeOnly_tPrivate {n s t : ℕ} (P : PreprocessedPIRScheme n s)
    (p g : Fin s → ℕ)
    (addr : (b : Fin s) → Bits (P.qlen b) → Fin (p b) → Fin (P.dlen b))
    (C : (b : Fin s) → XorCircuit (p b) (g b) (P.alen b))
    (hprivate : P.toPIRScheme.TPrivate t) :
    (probeOnly P p g addr C).toPIRScheme.TPrivate t :=
  hprivate

/-- A server in the transformed scheme only reads the stated positions. -/
theorem probeOnly_readsOnly {n s : ℕ} (P : PreprocessedPIRScheme n s)
    (p g : Fin s → ℕ)
    (addr : (b : Fin s) → Bits (P.qlen b) → Fin (p b) → Fin (P.dlen b))
    (C : (b : Fin s) → XorCircuit (p b) (g b) (P.alen b)) (b : Fin s) :
    ReadsOnly ((probeOnly P p g addr C).prep b) ((probeOnly P p g addr C).toPIRScheme.answer b) :=
  ⟨addr b, fun _ _ => rfl⟩

/-- The new communication is the length of the original queries plus the number of reads. -/
theorem probeOnly_comm_le {n s : ℕ} (P : PreprocessedPIRScheme n s)
    (p g : Fin s → ℕ)
    (addr : (b : Fin s) → Bits (P.qlen b) → Fin (p b) → Fin (P.dlen b))
    (C : (b : Fin s) → XorCircuit (p b) (g b) (P.alen b)) {B : ℝ}
    (hp : ∀ b, (p b : ℝ) ≤ B) :
    ((probeOnly P p g addr C).toPIRScheme.comm : ℝ) ≤
      (P.toPIRScheme.comm : ℝ) + s * B := by
  have hquery : (∑ b, (P.qlen b : ℝ)) ≤ (P.toPIRScheme.comm : ℝ) := by
    simp only [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, Nat.cast_sum, Nat.cast_add]
    exact Finset.sum_le_sum fun b _ => le_add_of_nonneg_right (Nat.cast_nonneg (P.alen b))
  have hprobes : (∑ b, (p b : ℝ)) ≤ s * B := by
    calc
      _ ≤ ∑ _ : Fin s, B := Finset.sum_le_sum fun b _ => hp b
      _ = _ := by simp
  simpa only [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, probeOnly, Nat.cast_sum,
    Nat.cast_add, Finset.sum_add_distrib] using add_le_add hquery hprobes

/-- For the finitely many small databases, every server returns the database on an empty query. -/
def fullDatabaseScheme (n t : ℕ) : PreprocessedPIRScheme n (t + 1) where
  slen := 0
  dlen _ := n
  qlen _ := 0
  alen _ := n
  prep _ db := db
  query _ _ _ := 0
  answer _ db _ := db
  reconstruct i _ ans := ans 0 i

theorem fullDatabaseScheme_correct (n t : ℕ) :
    (fullDatabaseScheme n t).toPIRScheme.Correct (pirTask n) :=
  fun _ _ _ => rfl

theorem fullDatabaseScheme_tPrivate (n t : ℕ) :
    (fullDatabaseScheme n t).toPIRScheme.TPrivate t :=
  fun _ _ _ _ _ => rfl

theorem fullDatabaseScheme_readsOnly (n t : ℕ) (b : Fin (t + 1)) :
    ReadsOnly ((fullDatabaseScheme n t).prep b) ((fullDatabaseScheme n t).toPIRScheme.answer b) :=
  ⟨fun _ i => i, fun _ _ => rfl⟩

theorem fullDatabaseScheme_comm (n t : ℕ) :
    (fullDatabaseScheme n t).toPIRScheme.comm = (t + 1) * n := by
  simp [Scheme.comm, PreprocessedPIRScheme.toPIRScheme, fullDatabaseScheme]

end DesignPIR.Lib.DepirT
