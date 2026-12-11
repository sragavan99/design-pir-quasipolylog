import DesignPIR.Defs.LowerBound

/-!
# Sanity checks for two-server schemes with affine reconstruction

Most examples draw their queries from a uniform seed (`ofSeed`). The first checks show that for
such a scheme privacy is the equal-counts condition of the counting model. The last examples have
a query distribution with infinite support; among them are divergent expected lengths and
entropies, which must come out as `⊤`.
-/

namespace DesignPIR.Sanity

open Finset
open scoped ENNReal

/-- The uniform distribution on a finite nonempty type. -/
private noncomputable def uniformSeed (Ω : Type) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ => (Fintype.card Ω : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

private theorem uniformSeed_support (Ω : Type) [Fintype Ω] [Nonempty Ω] :
    (uniformSeed Ω).support = Set.univ := by
  ext ω
  simp [uniformSeed, PMF.support_ofFintype]

/-- A scheme whose query pair is a function of a seed drawn uniformly from a finite set. -/
private noncomputable abbrev ofSeed {F : Type} {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (Query : Fin 2 → Type) [∀ b, Countable (Query b)] (alen : Fin 2 → ℕ)
    (query : Fin n → Ω → (b : Fin 2) → Query b)
    (answer : (b : Fin 2) → Bits n → Query b → Fin (alen b) → F) : LowerBoundScheme F n where
  Query := Query
  alen := alen
  law := fun i => (uniformSeed Ω).map (query i)
  answer := answer

section OfSeed

variable {F : Type} {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
  {Query : Fin 2 → Type} [∀ b, Countable (Query b)] {alen : Fin 2 → ℕ}
  {query : Fin n → Ω → (b : Fin 2) → Query b}
  {answer : (b : Fin 2) → Bits n → Query b → Fin (alen b) → F}

open Classical in
/-- For a seeded scheme, the probability of a query is the fraction of seeds producing it. -/
private theorem ofSeed_marginal_apply (i : Fin n) (b : Fin 2) (q : Query b) :
    (ofSeed Query alen query answer).marginal i b q =
      ((univ.filter fun ω => query i ω b = q).card : ℝ≥0∞) / Fintype.card Ω := by
  classical
  rw [LowerBoundScheme.marginal, PMF.map_comp, PMF.map_apply, tsum_fintype]
  simp only [uniformSeed, PMF.ofFintype_apply, Function.comp_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  simp [eq_comm]

/-- For a seeded scheme, the query pairs for a target are the pairs produced by some seed. -/
private theorem ofSeed_support (i : Fin n) :
    ((ofSeed Query alen query answer).law i).support = Set.range (query i) := by
  rw [PMF.support_map, uniformSeed_support, Set.image_univ]

open Classical in
/-- Privacy of a seeded scheme is the counting condition: each query to a server is produced
by equally many seeds for every target. -/
theorem ofSeed_private_iff :
    (ofSeed Query alen query answer).Private ↔ ∀ (b : Fin 2) (i i' : Fin n) (q : Query b),
      (univ.filter fun ω => query i ω b = q).card =
        (univ.filter fun ω => query i' ω b = q).card := by
  classical
  have hc0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := by simp
  have hct : (Fintype.card Ω : ℝ≥0∞) ≠ ⊤ := by simp
  constructor
  · intro h b i i' q
    have hq := DFunLike.congr_fun (h b i i') q
    rw [ofSeed_marginal_apply, ofSeed_marginal_apply] at hq
    rw [ENNReal.div_eq_div_iff hc0 hct hc0 hct] at hq
    exact_mod_cast (ENNReal.mul_right_inj hc0 hct).1 hq
  · intro h b i i'
    ext q
    rw [ofSeed_marginal_apply, ofSeed_marginal_apply, h b i i' q]

end OfSeed

/-- Both servers return the database with one added to every bit. -/
private noncomputable abbrev affineDownloadWith {Ω Q : Type} [Fintype Ω] [Nonempty Ω] [Countable Q]
    (query : Fin 2 → Ω → Q) : LowerBoundScheme F2 2 :=
  ofSeed (fun _ => Q) (fun _ => 2) (fun i ω _ => query i ω) (fun _ db _ j => db j + 1)

private noncomputable abbrev affineDownload : LowerBoundScheme F2 2 :=
  affineDownloadWith (fun (_ : Fin 2) (_ : Unit) => ())

private noncomputable abbrev targetQueries : LowerBoundScheme F2 2 :=
  affineDownloadWith (fun (i : Fin 2) (_ : Unit) => i)

private noncomputable abbrev uniformQueries : LowerBoundScheme F2 2 :=
  affineDownloadWith (fun (_ : Fin 2) (ω : Fin 2) => ω)

private noncomputable abbrev infiniteAmbient : LowerBoundScheme F2 2 :=
  affineDownloadWith (fun (_ : Fin 2) (_ : Unit) => (0 : ℕ))

private def downloadWeights (i : Fin 2) (b : Fin 2) : Bits 2 :=
  if b = 0 then Pi.single i 1 else 0

private theorem affineDownload_reconstructs (i : Fin 2) (q : (b : Fin 2) → affineDownload.Query b) :
    affineDownload.Reconstructs i q (downloadWeights i) 1 := by
  intro db
  have bit : ∀ x : F2, x = (if x = 1 then 1 else 0) := by decide
  fin_cases i <;>
    simp [affineDownload, affineDownloadWith, downloadWeights, Fin.sum_univ_two, dotProduct,
      add_assoc, CharTwo.add_self_eq_zero, ← bit]

example : affineDownload.Private := by
  intro b i i'
  rfl

example : affineDownload.LinearReconstruction := by
  intro i q _
  exact ⟨downloadWeights i, 1, affineDownload_reconstructs i q⟩

example : ¬ affineDownload.Reconstructs 0 (fun _ => ()) (downloadWeights 0) 0 := by
  intro h
  have hzero := h 0
  simp [affineDownload, affineDownloadWith, downloadWeights, Fin.sum_univ_two, dotProduct] at hzero

example : ¬ targetQueries.Private := by
  rw [ofSeed_private_iff]
  intro h
  have hq := h 0 0 1 (0 : Fin 2)
  simp [univ_unique] at hq

/-- The classical two-server scheme: server `0` gets a uniform subset `ω`, server `1` gets
`ω + e_i`, each answers the parity of the database on its subset, and the record is the sum. -/
private noncomputable abbrev xorScheme : LowerBoundScheme F2 2 :=
  ofSeed (fun _ => Bits 2) (fun _ => 1)
    (fun i (ω : Bits 2) b => if b = 0 then ω else ω + Pi.single i 1) (fun _ db q _ => q ⬝ᵥ db)

private theorem xor_count (b j : Fin 2) (q : Bits 2) :
    (univ.filter fun ω : Bits 2 => (if b = 0 then ω else ω + Pi.single j 1) = q).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨if b = 0 then q else q - Pi.single j 1, ?_⟩
  ext ω
  by_cases hb : b = 0 <;> simp [hb, eq_sub_iff_add_eq]

/-- The XOR scheme is private: each server's query is uniform for every target. -/
example : xorScheme.Private := by
  rw [ofSeed_private_iff]
  intro b i i' q
  convert (xor_count b i q).trans (xor_count b i' q).symm

/-- The XOR scheme reconstructs linearly, with both coefficient vectors `1` and offset `0`. -/
example : xorScheme.LinearReconstruction := by
  intro i q hq
  rw [ofSeed_support] at hq
  obtain ⟨ω, rfl⟩ := hq
  refine ⟨fun _ _ => 1, 0, ?_⟩
  intro db
  have bit : ∀ x : F2, x = (if x = 1 then 1 else 0) := by decide
  simp only [Fin.sum_univ_two, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, one_mul, add_zero, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  rw [← bit (db i)]
  simp only [Pi.add_apply, add_mul, Pi.single_apply, ite_mul, one_mul, zero_mul]
  revert db ω
  fin_cases i <;> decide

/-- Two servers that produce no answer symbols. -/
private noncomputable abbrev noAnswers : LowerBoundScheme F2 2 :=
  ofSeed (Ω := Unit) (fun _ => Unit) (fun _ => 0) (fun _ _ _ => ()) (fun _ _ _ => Fin.elim0)

example : ¬ noAnswers.LinearReconstruction := by
  intro h
  obtain ⟨v, θ, hrecon⟩ := h 0 (fun _ => ()) (by rw [ofSeed_support]; exact ⟨(), rfl⟩)
  have hzero : θ = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, Fin.sum_univ_zero] using hrecon 0
  have hone : θ = 1 := by
    simpa [dotProduct, Fin.sum_univ_two, Fin.sum_univ_zero] using hrecon (fun _ => 1)
  exact zero_ne_one (hzero.symm.trans hone)

example (b : Fin 2) : Infinite (infiniteAmbient.Query b) :=
  inferInstanceAs (Infinite ℕ)

example : infiniteAmbient.Private := by
  intro b i i'
  rfl

example : affineDownload.answerMatrix 0 () 0 0 = 1 ∧ affineDownload.answerMatrix 0 () 0 1 = 0 := by
  decide

/-- Each answer over `ZMod 3` is one plus the first database bit read in the field. -/
private noncomputable abbrev oddFieldAnswers : LowerBoundScheme (ZMod 3) 2 :=
  ofSeed (Ω := Unit) (fun _ => Unit) (fun _ => 1) (fun _ _ _ => ())
    (fun _ db _ _ => (if db 0 = 1 then 1 else 0) + 1)

example : oddFieldAnswers.answer 0 0 () 0 = 1 ∧
    oddFieldAnswers.answerMatrix 0 () 0 0 = 1 ∧
    oddFieldAnswers.answerMatrix 0 () 0 1 = 0 := by
  decide

example : affineDownload.answerCap = 2 ∧ noAnswers.answerCap = 1 := by
  decide

private theorem affineDownload_marginal (i b : Fin 2) : affineDownload.marginal i b () = 1 := by
  rw [ofSeed_marginal_apply]
  simp

private theorem uniformQueries_marginal (q : Fin 2) : uniformQueries.marginal 0 0 q = 2⁻¹ := by
  rw [ofSeed_marginal_apply]
  simp [Finset.filter_eq']

example : affineDownload.queryMass 0 0 {()} = 1 ∧ affineDownload.queryMass 0 0 ∅ = 0 := by
  simp only [LowerBoundScheme.queryMass, Finset.coe_singleton, Finset.coe_empty,
    PMF.toOuterMeasure_apply_singleton, MeasureTheory.measure_empty, ENNReal.toReal_zero, and_true]
  rw [affineDownload_marginal, ENNReal.toReal_one]

example : uniformQueries.queryMass 0 0 {0} = 1 / 2 := by
  simp only [LowerBoundScheme.queryMass, Finset.coe_singleton, PMF.toOuterMeasure_apply_singleton]
  rw [uniformQueries_marginal]
  simp

private def oneBit : Unit ↪ List Bool :=
  ⟨fun _ => [false], fun x y _ => Subsingleton.elim x y⟩

private def emptyBits : Unit ↪ List Bool :=
  ⟨fun _ => [], fun x y _ => Subsingleton.elim x y⟩

private theorem oneBit_length (x : affineDownload.Query 0) : (oneBit x).length = 1 := rfl

private theorem emptyBits_length (x : affineDownload.Query 0) : (emptyBits x).length = 0 := rfl

private theorem affineDownload_upload_const (c : Unit ↪ List Bool) :
    affineDownload.upload (fun _ => c) = (2 * (c ()).length : ℕ) := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun q => iSup_le fun _ => ?_
    have hq : ∀ b, q b = () := fun _ => rfl
    simp [Fin.sum_univ_two, hq, two_mul]
  · refine le_iSup_of_le 0 (le_iSup_of_le (fun _ => ()) (le_iSup_of_le ?_ ?_))
    · rw [ofSeed_support]
      exact ⟨(), rfl⟩
    · simp [Fin.sum_univ_two, two_mul]

example : affineDownload.upload (fun _ => oneBit) = 2 ∧
    affineDownload.upload (fun _ => emptyBits) = 0 := by
  rw [affineDownload_upload_const, affineDownload_upload_const, oneBit_length, emptyBits_length]
  simp

example : affineDownload.comm (fun _ => oneBit) = 6 ∧
    affineDownload.comm (fun _ => emptyBits) = 4 := by
  simp only [LowerBoundScheme.comm]
  rw [affineDownload_upload_const, affineDownload_upload_const, oneBit_length, emptyBits_length]
  simp [Nat.card_eq_fintype_card]
  norm_num

private theorem oddFieldAnswers_upload_const (c : Unit ↪ List Bool) :
    oddFieldAnswers.upload (fun _ => c) = (2 * (c ()).length : ℕ) := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun q => iSup_le fun _ => ?_
    have hq : ∀ b, q b = () := fun _ => rfl
    simp [Fin.sum_univ_two, hq, two_mul]
  · refine le_iSup_of_le 0 (le_iSup_of_le (fun _ => ()) (le_iSup_of_le ?_ ?_))
    · rw [ofSeed_support]
      exact ⟨(), rfl⟩
    · simp [Fin.sum_univ_two, two_mul]

/-- A symbol of `ZMod 3` takes `⌈log₂ 3⌉ = 2` bits. -/
private theorem zmod3_symbol_bits : ⌈Real.logb 2 (Nat.card (ZMod 3))⌉₊ = 2 := by
  rw [Nat.card_zmod, Nat.ceil_eq_iff (by norm_num)]
  push_cast
  constructor
  · rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num

/-- Over `ZMod 3` each answer symbol costs `⌈log₂ 3⌉ = 2` bits, so the two one-symbol answers
of `oddFieldAnswers` cost 4 bits on top of the upload. It fails if `comm` dropped the
per-symbol factor or rounded `log₂ 3` down; either would give `upload + 2`. -/
example : oddFieldAnswers.comm (fun _ => oneBit) = 6 ∧
    oddFieldAnswers.comm (fun _ => emptyBits) = 4 := by
  simp only [LowerBoundScheme.comm]
  rw [oddFieldAnswers_upload_const, oddFieldAnswers_upload_const, oneBit_length, emptyBits_length,
    zmod3_symbol_bits]
  norm_num [Fin.sum_univ_two]

example : affineDownload.queryLogCard = 1 ∧ targetQueries.queryLogCard = 2 := by
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, hlog]
    norm_num
  norm_num [LowerBoundScheme.queryLogCard, Nat.card_eq_fintype_card, hlog, hlog4]

example : affineDownload.expectedLength (fun _ => oneBit) 0 0 = 1 ∧
    affineDownload.expectedLength (fun _ => emptyBits) 0 0 = 0 := by
  simp only [LowerBoundScheme.expectedLength, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : affineDownload.Query 0) = () from rfl, affineDownload_marginal]
  exact ⟨by rw [oneBit_length]; simp, by rw [emptyBits_length]; simp⟩

example : affineDownload.entropy 0 0 = 0 := by
  simp only [LowerBoundScheme.entropy, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : affineDownload.Query 0) = () from rfl, affineDownload_marginal]
  simp

example : uniformQueries.entropy 0 0 = 1 := by
  have hlog : ENNReal.ofReal (-Real.logb 2 ((2 : ℝ≥0∞)⁻¹).toReal) = 1 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.logb_inv,
      Real.logb_self_eq_one (by norm_num), neg_neg, ENNReal.ofReal_one]
  simp only [LowerBoundScheme.entropy, tsum_fintype]
  rw [Finset.sum_congr rfl fun q _ => by rw [uniformQueries_marginal q, hlog, mul_one]]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (Fintype.card (uniformQueries.Query 0) : ℝ≥0∞) = 2 by simp]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- A distribution on `ℕ` with every value possible: `k` has probability `2^-(k+1)`. -/
private noncomputable def halving : PMF ℕ :=
  ⟨fun k => 2⁻¹ ^ (k + 1), by
    have h : ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) = 1 := by
      simp only [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
        ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    exact h ▸ CompleteLattice.summable.hasSum⟩

private theorem halving_support : halving.support = Set.univ := by
  ext k
  simp only [Set.mem_univ, iff_true, PMF.mem_support_iff]
  show (2⁻¹ : ℝ≥0∞) ^ (k + 1) ≠ 0
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)

/-- Both servers receive the same number `k`, drawn from `halving` whatever the target, and
return the whole database plus one. Its query distribution has infinite support. -/
private noncomputable abbrev paddedDownload : LowerBoundScheme F2 2 where
  Query := fun _ => ℕ
  alen := fun _ => 2
  law := fun _ => halving.map fun k _ => k
  answer := fun _ db _ j => db j + 1

example : paddedDownload.Private := by
  intro b i i'
  rfl

example : paddedDownload.LinearReconstruction := by
  intro i q _
  refine ⟨downloadWeights i, 1, fun db => ?_⟩
  have bit : ∀ x : F2, x = (if x = 1 then 1 else 0) := by decide
  fin_cases i <;>
    simp [downloadWeights, Fin.sum_univ_two, dotProduct, add_assoc, CharTwo.add_self_eq_zero,
      ← bit]

private theorem paddedDownload_mem_support (i : Fin 2) (k : ℕ) :
    (fun _ => k : (b : Fin 2) → paddedDownload.Query b) ∈ (paddedDownload.law i).support := by
  rw [PMF.support_map, halving_support, Set.image_univ]
  exact ⟨k, rfl⟩

example (i : Fin 2) : ((paddedDownload.law i).support).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => fun _ => k) ?_
    (paddedDownload_mem_support i)
  intro k k' h
  simpa using congrFun h 0

/-- Unary encoding of a number. -/
private def unary : (b : Fin 2) → paddedDownload.Query b ↪ List Bool :=
  fun _ => ⟨fun k => List.replicate k true, fun k k' h => by simpa using congrArg List.length h⟩

private theorem unary_length (b : Fin 2) (k : paddedDownload.Query b) : (unary b k).length = k :=
  List.length_replicate

/-- In unary, the queries of `paddedDownload` have unbounded length, so its upload is `⊤`. -/
example : paddedDownload.upload unary = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨k, hk⟩ := exists_nat_ge r
  calc (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hk
    _ ≤ ((∑ b, (unary b ((fun _ => k : (b : Fin 2) → paddedDownload.Query b) b)).length : ℕ) :
          ℝ≥0∞) := by
          simp only [Fin.sum_univ_two]
          rw [unary_length, unary_length]
          exact_mod_cast Nat.le_add_right k k
    _ ≤ paddedDownload.upload unary :=
      le_iSup_of_le 0 (le_iSup_of_le _ (le_iSup_of_le (paddedDownload_mem_support 0 k) le_rfl))

/-- `2^-(k+1) · 2^k = 1/2`. -/
private theorem inv_two_pow_succ_mul_two_pow (k : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (k + 1) * 2 ^ k = 2⁻¹ := by
  rw [pow_succ, mul_right_comm, ← mul_pow,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, one_mul]

/-- An outcome of probability `2^-m` carries `m` bits. -/
private theorem neg_logb_inv_two_pow (m : ℕ) :
    ENNReal.ofReal (-Real.logb 2 ((2⁻¹ : ℝ≥0∞) ^ m).toReal) = m := by
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.logb_pow, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num), mul_neg, mul_one, neg_neg, ENNReal.ofReal_natCast]

/-- The query marginal of `paddedDownload` is `halving` itself. -/
private theorem paddedDownload_marginal (i b : Fin 2) (k : paddedDownload.Query b) :
    paddedDownload.marginal i b k = 2⁻¹ ^ (k + 1) := by
  rw [LowerBoundScheme.marginal, PMF.map_comp]
  exact congrFun (congrArg DFunLike.coe (PMF.map_id halving)) k

/-- Encoding of `k` by `2^k` ones, injective because `2^k` determines `k`. -/
private def doublingUnary : (b : Fin 2) → paddedDownload.Query b ↪ List Bool :=
  fun _ => ⟨fun k => List.replicate (2 ^ k) true, fun k k' h =>
    Nat.pow_right_injective le_rfl (by simpa using congrArg List.length h)⟩

private theorem doublingUnary_length (b : Fin 2) (k : paddedDownload.Query b) :
    (doublingUnary b k).length = 2 ^ k :=
  List.length_replicate

/-- Under `doublingUnary` every term `2^-(k+1) · 2^k` of the expected query length of
`paddedDownload` is `1/2`, so the series diverges and the expected length is `⊤`. It fails if
`expectedLength` were a real `tsum` passed through `ENNReal.ofReal`: a real `tsum` of a
non-summable series is `0`. -/
example : paddedDownload.expectedLength doublingUnary 0 0 = ⊤ := by
  calc paddedDownload.expectedLength doublingUnary 0 0 = ∑' _ : ℕ, (2⁻¹ : ℝ≥0∞) :=
        tsum_congr fun k => by
          rw [paddedDownload_marginal, doublingUnary_length, Nat.cast_pow, Nat.cast_ofNat,
            inv_two_pow_succ_mul_two_pow]
    _ = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

/-- The entropy of `paddedDownload` is `∑ (k+1) 2^-(k+1) = 2`, finite although its expected
length under `doublingUnary` is `⊤`, so the two quantities are kept apart. It fails if `entropy`
were tied to the expected length of a code, if the logarithm were natural (giving `2 ln 2`), or
if the sign of the logarithm were dropped (giving `0`). -/
example : paddedDownload.entropy 0 0 = 2 := by
  have hreal : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (k + 1)) 2 := by
    have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 2⁻¹) (by norm_num)
    rw [← hasSum_nat_add_iff' 1] at h
    convert h using 1
    norm_num
  calc paddedDownload.entropy 0 0 =
        ∑' k : ℕ, ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ (k + 1)) :=
        tsum_congr fun k => by
          rw [paddedDownload_marginal, neg_logb_inv_two_pow, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
    _ = ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hreal.summable, hreal.tsum_eq]
    _ = 2 := ENNReal.ofReal_ofNat 2

/-- Block `r` of `blockLaw` holds `2^(2^r)` labels of total mass `2^-(r+1)`. -/
private theorem block_mass (r : ℕ) :
    ((2 ^ 2 ^ r : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (r + 1 + 2 ^ r) = 2⁻¹ ^ (r + 1) := by
  rw [pow_add, Nat.cast_pow, Nat.cast_ofNat, mul_comm, mul_assoc, ← mul_pow,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

/-- Labels `(r, j)` with `j < 2^(2^r)`, where `(r, j)` has probability `2^-(r+1+2^r)`: block `r`
has total mass `2^-(r+1)`, spread evenly over its `2^(2^r)` labels. -/
private noncomputable def blockLaw : PMF (Σ r : ℕ, Fin (2 ^ 2 ^ r)) :=
  ⟨fun x => 2⁻¹ ^ (x.1 + 1 + 2 ^ x.1), by
    have h : ∑' x : (Σ r : ℕ, Fin (2 ^ 2 ^ r)), (2⁻¹ : ℝ≥0∞) ^ (x.1 + 1 + 2 ^ x.1) = 1 := by
      rw [tsum_sigma']
      refine (tsum_congr fun r => ?_).trans halving.tsum_coe
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact block_mass r
    exact h ▸ CompleteLattice.summable.hasSum⟩

/-- Both servers receive the same label, drawn from `blockLaw` whatever the target, and return
the whole database plus one. -/
private noncomputable abbrev blockDownload : LowerBoundScheme F2 2 where
  Query := fun _ => Σ r : ℕ, Fin (2 ^ 2 ^ r)
  alen := fun _ => 2
  law := fun _ => blockLaw.map fun x _ => x
  answer := fun _ db _ j => db j + 1

/-- The query marginal of `blockDownload` is `blockLaw` itself. -/
private theorem blockDownload_marginal (i b : Fin 2) (x : blockDownload.Query b) :
    blockDownload.marginal i b x = 2⁻¹ ^ (x.1 + 1 + 2 ^ x.1) := by
  rw [LowerBoundScheme.marginal, PMF.map_comp]
  exact congrFun (congrArg DFunLike.coe (PMF.map_id blockLaw)) x

/-- The entropy of `blockDownload` is `⊤`: a label in block `r` carries `r + 1 + 2^r ≥ 2^r` bits,
so block `r` contributes at least `2^-(r+1) · 2^r = 1/2`. It fails if `entropy` were a real
`tsum` passed through `ENNReal.ofReal`, which turns the divergent series into `0`. -/
example : blockDownload.entropy 0 0 = ⊤ := by
  have h : blockDownload.entropy 0 0 = ∑' x : (Σ r : ℕ, Fin (2 ^ 2 ^ r)),
      (2⁻¹ : ℝ≥0∞) ^ (x.1 + 1 + 2 ^ x.1) * ((x.1 + 1 + 2 ^ x.1 : ℕ) : ℝ≥0∞) :=
    tsum_congr fun x => by rw [blockDownload_marginal, neg_logb_inv_two_pow]
  rw [h, tsum_sigma', ← top_le_iff]
  refine (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 2⁻¹) (by simp)).symm.trans_le
    (tsum_le_tsum fun r => ?_)
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, block_mass]
  refine (inv_two_pow_succ_mul_two_pow r).symm.trans_le ?_
  gcongr
  exact_mod_cast Nat.le_add_left (2 ^ r) (r + 1)

end DesignPIR.Sanity
