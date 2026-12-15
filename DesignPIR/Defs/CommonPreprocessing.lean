import DesignPIR.Defs.Probes

/-!
# PIR with a common preprocessed database
-/

namespace DesignPIR

/-- Preprocessing for `def:raw-probe` and `def:xor-probe`. This replaces
`PreprocessedPIRScheme` in the paper's preprocessing statements. There is one deterministic
preprocessing map, one stored length, and one string `DB'` from which all the servers answer. -/
structure CommonPreprocessedPIRScheme (n s : ℕ) where
  /-- The length of the uniform seed. -/
  slen : ℕ
  /-- The length of the common string. -/
  dlen : ℕ
  /-- The query length at each server. -/
  qlen : Fin s → ℕ
  /-- The answer length at each server. -/
  alen : Fin s → ℕ
  /-- The single deterministic preprocessing map. -/
  prep : Bits n → Bits dlen
  /-- The queries determined by the target and seed. -/
  query : Fin n → Bits slen → (b : Fin s) → Bits (qlen b)
  /-- Each server answers from the same stored string. -/
  answer : (b : Fin s) → Bits dlen → Bits (qlen b) → Bits (alen b)
  /-- Reconstruction from the target, seed and answers. -/
  reconstruct : Fin n → Bits slen → ((b : Fin s) → Bits (alen b)) → F2

/-- View a scheme with one stored string as a scheme whose server-indexed preprocessing
maps and storage lengths are constant in the server index. -/
def CommonPreprocessedPIRScheme.toPreprocessedPIRScheme {n s : ℕ}
    (P : CommonPreprocessedPIRScheme n s) : PreprocessedPIRScheme n s where
  slen := P.slen
  dlen _ := P.dlen
  qlen := P.qlen
  alen := P.alen
  prep _ := P.prep
  query := P.query
  answer := P.answer
  reconstruct := P.reconstruct

/-- The underlying PIR scheme applies the same preprocessing before each answer map. -/
def CommonPreprocessedPIRScheme.toPIRScheme {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) :
    PIRScheme n s :=
  P.toPreprocessedPIRScheme.toPIRScheme

/-- The blocks of `DB'` in `sec:depir-t`, in their storage order. -/
structure LeafTableLayout (n s : ℕ) where
  /-- The number of bits in each leaf's table. -/
  length : Fin s → ℕ
  /-- The leaf's table as a function of the database. -/
  table : (b : Fin s) → Bits n → Bits (length b)

/-- The concatenation occupies the sum of the block lengths. -/
def LeafTableLayout.storageLength {n s : ℕ} (L : LeafTableLayout n s) : ℕ :=
  ∑ b, L.length b

/-- Translate a position in block `b` to the position in `DB'` by adding the lengths of
the preceding blocks. -/
def LeafTableLayout.address {n s : ℕ} (L : LeafTableLayout n s) (b : Fin s)
    (i : Fin (L.length b)) : Fin L.storageLength :=
  finSigmaFinEquiv ⟨b, i⟩

/-- Store all leaf tables consecutively, in increasing block order. -/
def LeafTableLayout.concatenate {n s : ℕ} (L : LeafTableLayout n s) (x : Bits n) :
    Bits L.storageLength := fun i =>
  let pos : (b : Fin s) × Fin (L.length b) := finSigmaFinEquiv.symm i
  L.table pos.1 x pos.2

/-- `DB'` is the concatenation of the given blocks, with its length equal to their total. -/
def CommonPreprocessedPIRScheme.StoresLeafTables {n s : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (L : LeafTableLayout n s) : Prop :=
  ∃ h : P.dlen = L.storageLength, ∀ x, P.prep x = L.concatenate x ∘ Fin.cast h

/-- Raw probes of one block of the common string. The tuple of global addresses is obtained
by translating the tuple of block positions by the offset of that block. -/
def CommonPreprocessedPIRScheme.ReadsLeafOnly {n s : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (L : LeafTableLayout n s) (h : P.dlen = L.storageLength) (b : Fin s) : Prop :=
  ReadsOnly (fun x i => P.prep x (Fin.cast h.symm (L.address b i))) (P.toPIRScheme.answer b)

/-- Probes and fixed XOR gates for one block of the common string. Every probe is to a
position of `DB'` in that block. -/
def CommonPreprocessedPIRScheme.ReadsLeafWithXor {n s : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (L : LeafTableLayout n s) (h : P.dlen = L.storageLength) (b : Fin s) (p g : ℕ) : Prop :=
  ReadsWithXor (fun x i => P.prep x (Fin.cast h.symm (L.address b i)))
    (P.toPIRScheme.answer b) p g

/-- The probe and gate bounds of `thm:depir-t` with each server restricted to its own
block of the given concatenation. -/
def CommonPreprocessedPIRScheme.LeafProbeBounds {n s : ℕ} (P : CommonPreprocessedPIRScheme n s)
    (L : LeafTableLayout n s) (ε Kanswer : ℝ) : Prop :=
  ∃ h : P.dlen = L.storageLength,
    (∀ x, P.prep x = L.concatenate x ∘ Fin.cast h) ∧
    ∀ b : Fin s, ∃ p g : ℕ,
      (p : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧ (g : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧
        P.ReadsLeafWithXor L h b p g

/-- In the two-server part of `cor:depir-no-prep` the stored input is the database itself. -/
def CommonPreprocessedPIRScheme.StoresDatabase {n s : ℕ}
    (P : CommonPreprocessedPIRScheme n s) : Prop :=
  ∃ h : P.dlen = n, ∀ x, P.prep x = x ∘ Fin.cast h

/-- `thm:depir-two`. This replaces `PreprocessedPIRScheme.DepirTwoConclusion` for a scheme
with one common stored string. -/
def CommonPreprocessedPIRScheme.DepirTwoConclusion {n : ℕ} (P : CommonPreprocessedPIRScheme n 2)
    (α ε C Kstorage Kanswer : ℝ) : Prop :=
  P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
    (P.dlen : ℝ) ≤ Kstorage * (n : ℝ) ^ α ∧
    ∀ b : Fin 2,
      ((P.qlen b + P.alen b : ℕ) : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3) ∧
      ∃ p g : ℕ, (p : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧ (g : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧
        ReadsWithXor P.prep (P.toPIRScheme.answer b) p g

/-- `thm:depir-t`. This replaces `PreprocessedPIRScheme.DepirTConclusion` for a scheme
with one common stored string. The probe and gate bounds are per answer. -/
def CommonPreprocessedPIRScheme.DepirTConclusion {n t : ℕ}
    (P : CommonPreprocessedPIRScheme n (t + 1)) (α ε C Kstorage Kanswer : ℝ) : Prop :=
  P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
    (P.toPIRScheme.comm : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ (2 * Nat.clog 2 (t + 1) + 1)) ∧
    (P.dlen : ℝ) ≤ Kstorage * (n : ℝ) ^ α ∧
    ∀ b : Fin (t + 1),
      ∃ p g : ℕ, (p : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧ (g : ℝ) ≤ Kanswer * (n : ℝ) ^ ε ∧
        ReadsWithXor P.prep (P.toPIRScheme.answer b) p g

/-- `thm:intro-depir`. This replaces `PreprocessedPIRScheme.IntroDepirConclusion` for a
scheme with one common stored string. -/
def CommonPreprocessedPIRScheme.IntroDepirConclusion {n : ℕ} (P : CommonPreprocessedPIRScheme n 2)
    (α C Kstorage : ℝ) : Prop :=
  P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate 1 ∧
    (P.toPIRScheme.comm : ℝ) ≤ (2 : ℝ) ^ (C * loglog n ^ 3) ∧
    (P.dlen : ℝ) ≤ Kstorage * (n : ℝ) ^ α

end DesignPIR
