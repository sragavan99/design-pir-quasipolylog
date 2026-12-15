import DesignPIR.Defs.Codes
import DesignPIR.Defs.MultiServer
import DesignPIR.Sanity.Schemes
import DesignPIR.Statements.Codes

/-! # Sanity checks for XOR decoders and distributed point functions -/

namespace DesignPIR.Sanity

open Finset MeasureTheory

/-- Equal fiber counts give equality of each key distribution under a uniform seed. -/
theorem dpf_perfectlySecure_iff_lawOf {n s : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    {hn : 1 ≤ n} {hs : 1 ≤ s} (D : DPF n s G hn hs) :
    D.PerfectlySecure ↔ ∀ b i i' g g',
      lawOf (fun ω => D.gen i g ω b) = lawOf (fun ω => D.gen i' g' ω b) := by
  classical
  have hc0 : ((univ : Finset D.Seed).card : ENNReal) ≠ 0 := by simp
  have hct : ((univ : Finset D.Seed).card : ENNReal) ≠ ⊤ := by simp
  constructor
  · intro h b i i' g g'
    let _ : MeasurableSpace (D.keys b) := ⊤
    refine Measure.ext_of_singleton fun k => ?_
    rw [lawOf_singleton, lawOf_singleton]
    congr 2
    exact_mod_cast h b i i' g g' k
  · intro h b i i' g g' k
    have hm := congrArg (fun μ => μ {k}) (h b i i' g g')
    simp only [lawOf_singleton] at hm
    rw [ENNReal.div_eq_div_iff hc0 hct hc0 hct] at hm
    have hcount := (ENNReal.mul_right_inj hc0 hct).1 hm
    exact_mod_cast hcount

/-- Equal coordinate masses give the uniform law on the finite set of positions. -/
theorem perfectlySmooth_iff_uniformOn {n s : ℕ} {Pos : Type} [Fintype Pos]
    {C : Bits n → Pos → F2} {hn : 1 ≤ n} {hs : 1 ≤ s} {hPos : Nonempty Pos}
    (d : XorDecoder C s hn hs hPos) :
    d.PerfectlySmooth ↔ ∀ i b,
      @PMF.toMeasure Pos ⊤ ((d.dist i).map fun ν => ν b) = uniformOn Pos := by
  classical
  let _ : MeasurableSpace Pos := ⊤
  have hmass (i : Fin n) (b : Fin s) (p : Pos) :
      (((d.dist i).map fun ν => ν b).toMeasure {p} = uniformOn Pos {p}) ↔
        (d.dist i).map (fun ν => ν b) p = (Fintype.card Pos : ENNReal)⁻¹ := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton p), uniformOn,
      Measure.uniformOfFinset_apply_singleton_of_mem (mem_univ p), card_univ]
  exact ⟨fun h i b => Measure.ext_of_singleton fun p => (hmass i b p).2 (h i b p),
    fun h i b p => (hmass i b p).1 (congrArg (fun μ => μ {p}) (h i b))⟩

/-- The identity code reads the target position. -/
private noncomputable def readBit (n : ℕ) (hn : 1 ≤ n) :
    XorDecoder (id : Bits n → Bits n) 1 hn (by decide) (Fin.pos_iff_nonempty.mp hn) where
  dist := fun i => PMF.pure (fun _ => i)

example (n : ℕ) (hn : 1 ≤ n) : (readBit n hn).Exact := by
  intro x i ν hν
  have he : ν = fun _ => i := by simpa [readBit] using hν
  subst ν
  simp

example : (readBit 1 (by decide)).PerfectlySmooth := by
  intro i b p
  rw [Subsingleton.elim p i]
  simp [readBit, PMF.pure_map]

example : ¬ (readBit 2 (by decide)).PerfectlySmooth := by
  intro h
  have hmass := h 0 0 1
  have hne : (1 : Fin 2) ≠ 0 := by decide
  norm_num [readBit, PMF.pure_map, hne] at hmass
  exact (ENNReal.inv_ne_zero.mpr (by simp)) hmass.symm

/-- A codeword of all zeros cannot recover a nonzero bit. -/
private noncomputable def readZero :
    XorDecoder (fun _ : Bits 1 => (0 : Bits 1)) 1 (by decide) (by decide) inferInstance where
  dist := fun _ => PMF.pure (fun _ => 0)

example : ¬ readZero.Exact := by
  intro h
  have hz := h 1 0 (fun _ => 0) (by simp [readZero])
  simp at hz

/-! ### Decoders with two records and several queries -/

/-- The uniform law on a finite nonempty type, as a probability mass function. -/
private noncomputable def uniformPMF (Ω : Type) [Fintype Ω] [Nonempty Ω] : PMF Ω :=
  PMF.ofFintype (fun _ => (Fintype.card Ω : ENNReal)⁻¹) (by
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by simp) (by simp))

/-- The image of the uniform law under a bijection is uniform on the target. -/
private theorem uniformPMF_map_equiv {Ω Pos : Type} [Fintype Ω] [Nonempty Ω] [Fintype Pos]
    (e : Ω ≃ Pos) (p : Pos) :
    (uniformPMF Ω).map e p = (Fintype.card Pos : ENNReal)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.card_congr e.symm,
    Fintype.sum_eq_single (e.symm p) fun ω hω =>
      ite_eq_right_iff.2 fun h => absurd (by simp [h]) hω]
  simp [uniformPMF, Fintype.card_congr e]

/-- A decoder that adds the fixed offsets `off i` to one uniform position. -/
private noncomputable def shiftDecoder {n s : ℕ} {Pos : Type} [Fintype Pos] [AddGroup Pos]
    (C : Bits n → Pos → F2) (hn : 1 ≤ n) (hs : 1 ≤ s) (off : Fin n → Fin s → Pos) :
    XorDecoder C s hn hs ⟨0⟩ where
  dist := fun i => (uniformPMF Pos).map fun r b => r + off i b

/-- Each query of a shift decoder is a translate of a uniform position, hence uniform. -/
private theorem shiftDecoder_perfectlySmooth {n s : ℕ} {Pos : Type} [Fintype Pos]
    [AddGroup Pos] (C : Bits n → Pos → F2) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (off : Fin n → Fin s → Pos) : (shiftDecoder C hn hs off).PerfectlySmooth := by
  intro i b p
  rw [shiftDecoder, PMF.map_comp]
  exact uniformPMF_map_equiv (Equiv.addRight (off i b)) p

/-- The Hadamard code on two message bits: position `a` holds `⟨x, a⟩`. -/
private def hadamard2 (x a : Bits 2) : F2 := ∑ j, x j * a j

/-- The two-query Hadamard decoder: for target `i` it queries `r` and `r + eᵢ`, `r` uniform. -/
private noncomputable abbrev hadamardDecoder :=
  shiftDecoder hadamard2 (by decide) (by decide) fun i => ![0, Pi.single i 1]

/-- Checks that the Hadamard decoder is exact with two queries, each of which alone is not
the target bit. Catches an `Exact` that asks the first (or every) query to return `x i`. -/
example : hadamardDecoder.Exact := by
  intro x i ν hν
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hν
  fin_cases i <;> simp [hadamard2, Fin.sum_univ_two, Pi.single_apply] <;> ring_nf <;>
    simp [CharTwo.two_eq_zero]

/-- Checks that the Hadamard decoder is perfectly smooth with `|Pos| = 4`, `s = 2`, `n = 2`.
Catches a `PerfectlySmooth` normalised by `1/s` or `1/n`, or asking for a uniform query tuple. -/
example : hadamardDecoder.PerfectlySmooth :=
  shiftDecoder_perfectlySmooth _ _ _ _

/-- The doubled code on two records: position `v` of `Bits 3`, read as a query `(v 0, v 1)`
and a mask `v 2`, holds `v 2 ⟨x, (v 0, v 1)⟩`. -/
private def doubled2 (x : Bits 2) (v : Bits 3) : F2 := v 2 * (x 0 * v 0 + x 1 * v 1)

/-- The unit vector of `Bits 3` at `j`. -/
private abbrev unit3 (j : Fin 3) : Bits 3 := Pi.single j 1

/-- The four-query decoder of the doubling compiler on two records: for target `i` and a
uniform `s`, it queries `s`, `s + e₂`, `s + eᵢ` and `s + (eᵢ + e₂)`. -/
private noncomputable abbrev doubledDecoder :=
  shiftDecoder doubled2 (by decide) (by decide : 1 ≤ 4) fun i =>
    ![0, unit3 2, unit3 i.castSucc, unit3 i.castSucc + unit3 2]

/-- Checks that the four masked answers sum to `x i`. Catches an `Exact` that reads only some
of the `s` queries. Every fixed proper subset of the four queries fails to recover the target for
some message and seed. -/
example : doubledDecoder.Exact := by
  intro x i ν hν
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hν
  fin_cases i <;> simp [doubled2, Fin.sum_univ_four] <;> ring_nf <;>
    simp [CharTwo.two_eq_zero, show (4 : F2) = 0 by decide]

/-- Checks perfect smoothness with eight positions and four queries. Catches a normaliser
`1/s` or `1/n` in place of `1/|Pos|`. -/
example : doubledDecoder.PerfectlySmooth :=
  shiftDecoder_perfectlySmooth _ _ _ _

/-- Checks the coset clause of `cor_4ldc_doubling`, restated: every query tuple is the coset
`s + span {eᵢ, e₂}` of one plane. Catches a clause without the translate (`u = 0`), since `s`
ranges outside the plane. -/
example (i : Fin 2) : ∃ V : Submodule F2 (Bits 3), Module.finrank F2 V = 2 ∧
    ∀ ν ∈ (doubledDecoder.dist i).support, ∃ u : Bits 3, Set.range ν = {v | v - u ∈ V} := by
  refine ⟨Submodule.span F2 (Set.range ![unit3 i.castSucc, unit3 2]), ?_, ?_⟩
  · rw [finrank_span_eq_card, Fintype.card_fin]
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h0 := congrFun h i.castSucc
    have h2 := congrFun h 2
    fin_cases i <;> simp_all
  · intro ν hν
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hν
    refine ⟨s, ?_⟩
    ext v
    simp only [Set.mem_range, Set.mem_ofPred_eq, Submodule.mem_span_range_iff_exists_fun,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact ⟨![0, 0], by simp⟩
      · exact ⟨![0, 1], by simp⟩
      · exact ⟨![1, 0], by simp⟩
      · exact ⟨![1, 1], by simp⟩
    · rintro ⟨c, hc⟩
      have hv : v = s + (c 0 • unit3 i.castSucc + c 1 • unit3 2) := by rw [hc]; abel
      have h01 : ∀ a : F2, a = 0 ∨ a = 1 := by decide
      rcases h01 (c 0) with h | h <;> rcases h01 (c 1) with h' | h'
      · exact ⟨0, by simp [hv, h, h']⟩
      · exact ⟨1, by simp [hv, h, h']⟩
      · exact ⟨2, by simp [hv, h, h']⟩
      · exact ⟨3, by simp [hv, h, h']⟩

/-! ### Distributed point functions -/

example : pointFunction (0 : Fin 2) (1 : F2) 0 = 1 := by decide

example : pointFunction (0 : Fin 2) (1 : F2) 1 ≠ 1 := by decide

/-- The two strings of length one. -/
private def oneBitKeys : Finset (List F2) := {[0], [1]}

/-- Encode a bit as a singleton string. -/
private def encodeKey (g : F2) : oneBitKeys :=
  ⟨[g], by fin_cases g <;> decide⟩

private theorem encodeKey_injective : Function.Injective encodeKey := by
  intro x y h
  have he := congrArg Subtype.val h
  simpa [encodeKey] using he

/-- With one possible index, the two keys are a bit and its sum with the point value. -/
private abbrev sharePoint : DPF 1 2 F2 (by decide) (by decide) where
  Seed := F2
  keys := fun _ => oneBitKeys
  gen := fun _ g ω b => encodeKey (if b = 0 then ω else ω + g)
  eval := fun _ k _ => k.val.headD 0

example : sharePoint.Correct := by
  intro i g ω z
  rw [Subsingleton.elim z i]
  simp [Fin.sum_univ_two, pointFunction, encodeKey, ← add_assoc,
    CharTwo.add_self_eq_zero]

example : sharePoint.PerfectlySecure := by
  classical
  intro b i i' g g' k
  have hcard (g : F2) :
      (univ.filter fun ω : F2 => encodeKey (if b = 0 then ω else ω + g) = k).card = 1 := by
    obtain ⟨k, hk⟩ := k
    have hkCases : k = [0] ∨ k = [1] := by
      simpa only [oneBitKeys, mem_insert, mem_singleton] using hk
    have hex : ∃ v : F2, (⟨k, hk⟩ : oneBitKeys) = encodeKey v := by
      rcases hkCases with h | h
      · exact ⟨0, Subtype.ext h⟩
      · exact ⟨1, Subtype.ext h⟩
    obtain ⟨v, hv⟩ := hex
    rw [hv, card_eq_one]
    by_cases hb : b = 0
    · refine ⟨v, ?_⟩
      ext ω
      simp [hb, encodeKey_injective.eq_iff]
    · refine ⟨v - g, ?_⟩
      ext ω
      simp [hb, encodeKey_injective.eq_iff, eq_sub_iff_add_eq]
  exact (hcard g).trans (hcard g').symm

example : sharePoint.keySize = 1 := by decide

/-- An empty key with a constant zero evaluator fails for a nonzero point value. -/
private abbrev zeroPoint : DPF 1 1 F2 (by decide) (by decide) where
  Seed := Unit
  keys := fun _ => {[], [1]}
  gen := fun _ _ _ _ => ⟨[], by simp⟩
  eval := fun _ _ _ => 0

example : ¬ zeroPoint.Correct := by
  intro h
  have hzero := h 0 1 () 0
  simp [pointFunction] at hzero

example : zeroPoint.keySize ≠ 1 := by decide

/-- Sending the point value as the key reveals it. -/
private abbrev revealPoint : DPF 1 1 F2 (by decide) (by decide) where
  Seed := Unit
  keys := fun _ => oneBitKeys
  gen := fun _ g _ _ => encodeKey g
  eval := fun _ k _ => k.val.headD 0

example : ¬ revealPoint.PerfectlySecure := by
  classical
  intro h
  have hcount := h 0 0 0 0 1 (encodeKey 0)
  simp [revealPoint, encodeKey_injective.eq_iff] at hcount

/-! ### A distributed point function on two records -/

/-- The four strings of length two. -/
private def twoBitKeys : Finset (List F2) := univ.image (List.ofFn : Bits 2 → List F2)

/-- Encode a two-bit vector as a string of length two. -/
private def encodePair (v : Bits 2) : twoBitKeys :=
  ⟨List.ofFn v, mem_image_of_mem _ (mem_univ v)⟩

private theorem encodePair_injective : Function.Injective encodePair :=
  fun _ _ h => List.ofFn_injective (congrArg Subtype.val h)

private theorem encodePair_surjective : Function.Surjective encodePair := by
  rintro ⟨k, hk⟩
  obtain ⟨v, -, rfl⟩ := mem_image.1 hk
  exact ⟨v, rfl⟩

private theorem encodePair_getD (v : Bits 2) (z : Fin 2) :
    (encodePair v).val.getD z 0 = v z := by
  fin_cases z <;> rfl

/-- The truth-table DPF on two records: party 0 holds a uniform vector `r` and party 1 holds
`r + g eᵢ`; each party outputs the entry of its vector at the position. -/
private abbrev tablePoint : DPF 2 2 F2 (by decide) (by decide) where
  Seed := Bits 2
  keys := fun _ => twoBitKeys
  gen := fun i g r b => encodePair (if b = 0 then r else r + Pi.single i g)
  eval := fun _ k z => k.val.getD z 0

/-- Checks correctness at `z ≠ i`, where the sum must be `0`, as well as at `z = i`. Catches a
`Correct` that compares the sum with `g` at every position, which `sharePoint` passes. -/
example : tablePoint.Correct := by
  intro i g r z
  simp only [Fin.sum_univ_two, encodePair_getD]
  simp [← add_assoc, CharTwo.add_self_eq_zero, pointFunction, Pi.single_apply]

/-- Checks that each single key is uniform for every target and value. Catches a
`PerfectlySecure` stated for the joint key tuple, which reveals `g eᵢ`. -/
example : tablePoint.PerfectlySecure := by
  classical
  intro b i i' g g' k
  obtain ⟨v, rfl⟩ := encodePair_surjective k
  have hcard (i : Fin 2) (g : F2) :
      (univ.filter fun r : Bits 2 =>
        encodePair (if b = 0 then r else r + Pi.single i g) = encodePair v).card = 1 := by
    rw [card_eq_one]
    by_cases hb : b = 0
    · exact ⟨v, by ext r; simp [hb, encodePair_injective.eq_iff]⟩
    · exact ⟨v - Pi.single i g, by
        ext r; simp [hb, encodePair_injective.eq_iff, eq_sub_iff_add_eq]⟩
  exact (hcard i g).trans (hcard i' g').symm

/-- Checks that key size counts bits. Catches a `keySize` that counts the admissible keys
(four here). -/
example : tablePoint.keySize = 2 := by decide

/-- Party 1 adds `g` at every position, so the evaluations sum to `g` everywhere. -/
private abbrev constPoint : DPF 2 2 F2 (by decide) (by decide) :=
  { tablePoint with gen := fun _ g r b => encodePair (if b = 0 then r else r + fun _ => g) }

/-- Checks that a sum equal to `g` off the target is rejected. Catches a `Correct` that
compares only at `z = i`. -/
example : ¬ constPoint.Correct := by
  intro h
  have h1 := h 0 1 (0 : Bits 2) 1
  simp only [Fin.sum_univ_two, encodePair_getD] at h1
  simp [pointFunction] at h1

/-- Party 0's key is the unit vector at the target, while party 1's key is uniform. -/
private abbrev leakTarget : DPF 2 2 F2 (by decide) (by decide) :=
  { tablePoint with
    gen := fun i g r b => encodePair (if b = 0 then Pi.single i 1 else r + Pi.single i g) }

/-- Checks that a key revealing the target is insecure when no key reveals the value.
Catches a `PerfectlySecure` that compares point values at a fixed target only. -/
example : ¬ leakTarget.PerfectlySecure := by
  intro h
  have hcount := h 0 0 1 0 0 (encodePair (Pi.single 0 1))
  have hne : (Pi.single 1 1 : Bits 2) ≠ Pi.single 0 1 := by decide
  simp [encodePair_injective.eq_iff, hne] at hcount

/-! ### Unequal key lengths -/

/-- The strings of length two, and the strings of length three that end in a zero. -/
private def padKeys : Finset (List F2) :=
  univ.image (List.ofFn : Bits 2 → List F2) ∪ univ.image fun v : Bits 2 => List.ofFn v ++ [0]

/-- Encode a two-bit vector as a string of length two. -/
private def encodeShort (v : Bits 2) : padKeys :=
  ⟨List.ofFn v, mem_union_left _ (mem_image_of_mem _ (mem_univ v))⟩

/-- Encode a two-bit vector as a string of length three, padded by a trailing zero. -/
private def encodeLong (v : Bits 2) : padKeys :=
  ⟨List.ofFn v ++ [0],
    mem_union_right _ (mem_image_of_mem (fun v : Bits 2 => List.ofFn v ++ [0]) (mem_univ v))⟩

/-- Helper: the evaluator of `padPoint` reads bit `z` of a two-bit key. -/
private theorem encodeShort_getD (v : Bits 2) (z : Fin 2) :
    (encodeShort v).val.getD z 0 = v z := by
  fin_cases z <;> rfl

/-- Helper: the evaluator of `padPoint` reads bit `z` of a padded key and never the trailing
zero. -/
private theorem encodeLong_getD (v : Bits 2) (z : Fin 2) :
    (encodeLong v).val.getD z 0 = v z := by
  fin_cases z <;> rfl

/-- `tablePoint` with only party 1's key padded by one ignored trailing zero: party 0 holds the
two bits `r` and party 1 holds the three bits `r + g eᵢ`, `0`. -/
private abbrev padPoint : DPF 2 2 F2 (by decide) (by decide) where
  Seed := Bits 2
  keys := fun _ => padKeys
  gen := fun i g r b => if b = 0 then encodeShort r else encodeLong (r + Pi.single i g)
  eval := fun _ k z => k.val.getD z 0

/-- Checks that the padded DPF is still correct: the evaluator ignores party 1's trailing bit,
so the size checks below are made on a correct DPF. Catches a `Correct` that constrains the key
strings themselves, such as their lengths, rather than only the evaluations. -/
example : padPoint.Correct := by
  intro i g r z
  rw [Fin.sum_univ_two]
  change (encodeShort r).val.getD z 0 + (encodeLong (r + Pi.single i g)).val.getD z 0 = _
  rw [encodeShort_getD, encodeLong_getD]
  simp [← add_assoc, CharTwo.add_self_eq_zero, pointFunction, Pi.single_apply]

/-- Checks that deterministic padding of one party's key keeps perfect security. Catches a
`PerfectlySecure` that compares the key laws of different parties, which `tablePoint` passes. -/
example : padPoint.PerfectlySecure := by
  classical
  intro b i i' g g' k
  by_cases hb : b = 0
  · exact card_equiv (Equiv.refl _) (by simp [hb])
  · have hcard (i : Fin 2) (g : F2) :
        (univ.filter fun r : Bits 2 => padPoint.gen i g r b = k).card =
          (univ.filter fun u : Bits 2 => encodeLong u = k).card :=
      card_equiv (Equiv.addRight (Pi.single i g)) (by simp [hb])
    exact (hcard i g).trans (hcard i' g').symm

/-- Checks that party 0's generated keys all have length two: the maximum in `keySize`
restricted to party 0 is `2`. This is the value a `keySize` reading only party 0 would give, so
together with the next check it shows that the two lengths differ. -/
example : (univ : Finset (Fin 2 × F2 × Bits 2)).sup
    (fun ⟨i, g, r⟩ => (padPoint.gen i g r 0).val.length) = 2 := by decide

/-- Checks that key size is the maximum over all parties: party 1's keys have length three.
Catches a `keySize` that reads only party 0's keys, which gives `2` here. -/
example : padPoint.keySize = 3 := by decide

/-! ### Schemes -/

/-- Downloading the database meets the colluding-server hypotheses at equality. -/
example : ∃ P : PIRScheme 2 1, P.Correct (pirTask 2) ∧ P.TPrivate 1 ∧ (∑ b, P.alen b) = 2 :=
  ⟨download 2, download_correct 2, download_private 2, by decide⟩

/-- The classical XOR scheme is a correct, private, linear input to the code compiler. -/
example : ∃ P : PIRScheme 2 2,
    P.Correct (pirTask 2) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction := by
  refine ⟨xorScheme 2, xorScheme_correct 2, xorScheme_private 2, xorScheme_linearAnswers 2,
    fun _ => rfl, ?_⟩
  intro _ x
  simp [xorScheme, Fin.sum_univ_two]

/-! ### The doubling compiler feeding the code compiler -/

/-- Conditional check, assuming the frozen statement `lem_doubling_compile` (no proof is used),
that the single-mask branch fits part (b) of `lem_smooth_code_compile`. The input is a correct,
private two-server scheme whose servers both answer by one map `Ans` on `Qd`-bit queries with
`A`-bit answers, with linear reconstruction by one vector `c st` per state. The returned scheme
has the common one-bit answer `⟨m, Ans(q)⟩` on packed `(Qd + A)`-bit queries: the original
query in the first `Qd` positions (`Fin.castAdd`) and the mask `m` in the last `A`
(`Fin.natAdd`). Uniform input queries give uniform output queries. Catches an answer clause that
is missing, holds only for queries that occur, or packs the mask before the query. Catches a
query clause or seed map under which the mask is not a uniform seed component plus `e • c st`,
since uniform queries would then not follow. -/
private theorem doubling_compile_fits_smooth (hd : Statements.lem_doubling_compile) {n : ℕ}
    (hn : 2 ≤ n) (P : PIRScheme n 2) (hP : P.Correct (pirTask n)) (hpriv : P.TPrivate 1)
    {A : ℕ} (hA : ∀ b, P.alen b = A) (c : P.State → Bits A)
    (hrec : ∀ (st : P.State) (x : (b : Fin 2) → Bits (P.alen b)),
      P.reconstruct st x = ∑ b, ∑ j, c st (Fin.cast (hA b) j) * x b j)
    {Qd : ℕ} (hq : ∀ b, P.qlen b = Qd) (Ans : Bits n → Bits Qd → Bits A)
    (hans : ∀ b db qu,
      P.answer b db qu = Ans db (qu ∘ Fin.cast (hq b).symm) ∘ Fin.cast (hA b)) :
    ∃ Q : PIRScheme n 4, Q.Correct (pirTask n) ∧ Q.TPrivate 1 ∧ Q.XorReconstruction ∧
      (P.LinearAnswers → Q.LinearAnswers) ∧
      Q.HasCommonBitAnswer (Qd + A) (fun db q =>
        ∑ j, q (Fin.natAdd Qd j) * Ans db (fun k => q (Fin.castAdd A k)) j) ∧
      (P.UniformQueries → Q.UniformQueries) := by
  classical
  obtain ⟨-, h2⟩ := hd n P hn hP hpriv
  obtain ⟨Q, party, hQ, seed, hQc, hQp, hQx, hQl, hqry, hresp⟩ := h2 A hA c hrec
  have hQ' : ∀ b', Q.qlen b' = Qd + A := by
    intro b'
    obtain ⟨⟨b, e⟩, rfl⟩ := party.surjective b'
    rw [hQ b e, hq b]
  refine ⟨Q, hQc, hQp, hQx, hQl, ⟨hQ', hQx.1, ?_⟩, ?_⟩
  · intro b' db q
    obtain ⟨⟨b, e⟩, rfl⟩ := party.surjective b'
    have h := hresp b e db (fun k => q (Fin.castAdd A (Fin.cast (hq b) k)))
      (fun j => q (Fin.natAdd Qd j))
    have hlay : (Fin.append (fun k => q (Fin.castAdd A (Fin.cast (hq b) k)))
        (fun j => q (Fin.natAdd Qd j)) ∘ Fin.cast (hQ b e)) =
          q ∘ Fin.cast (hQ' (party (b, e))) := by
      funext x
      simp only [Function.comp_apply]
      have key : ∀ y : Fin (P.qlen b + A), ∀ hy : y.val < Qd + A,
          Fin.append (fun k => q (Fin.castAdd A (Fin.cast (hq b) k)))
            (fun j => q (Fin.natAdd Qd j)) y = q ⟨y.val, hy⟩ := by
        intro y
        refine Fin.addCases (motive := fun y : Fin (P.qlen b + A) => ∀ hy : y.val < Qd + A,
          Fin.append (fun k => q (Fin.castAdd A (Fin.cast (hq b) k)))
            (fun j => q (Fin.natAdd Qd j)) y = q ⟨y.val, hy⟩) ?_ ?_ y
        · intro k hy; rw [Fin.append_left]; rfl
        · intro j hy; rw [Fin.append_right]; congr 1; ext; simp [hq b]
      exact key _ _
    rw [hlay] at h
    have h1 : ∀ j : Fin (Q.alen (party (b, e))),
        j = Fin.cast (hQx.1 (party (b, e))).symm 0 := by
      intro j; ext
      have := j.isLt; have h' := hQx.1 (party (b, e))
      simp only [Fin.val_cast, Fin.val_zero]; omega
    rw [Fintype.sum_eq_single (Fin.cast (hQx.1 (party (b, e))).symm 0)
      (fun j hj => absurd (h1 j) hj)] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hans]
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    congr 2
  · intro hU b' i q'
    obtain ⟨⟨b, e⟩, rfl⟩ := party.surjective b'
    set w := q' ∘ Fin.cast (hQ b e).symm with hw
    -- The query is `q'` iff its prefix is that of `w` and its mask completes the suffix of `w`.
    have hiff : ∀ ω, (Q.query i ω).2 (party (b, e)) = q' ↔
        (P.query i (seed ω).1).2 b = (fun k => w (Fin.castAdd A k)) ∧
          (seed ω).2 =
            (fun j => w (Fin.natAdd (P.qlen b) j)) - e • c (P.query i (seed ω).1).1 := by
      intro ω
      have hqω : (Q.query i ω).2 (party (b, e)) ∘ Fin.cast (hQ b e).symm =
          Fin.append ((P.query i (seed ω).1).2 b)
            ((seed ω).2 + e • c (P.query i (seed ω).1).1) := hqry i ω b e
      constructor
      · intro h
        rw [h, ← hw] at hqω
        rw [hqω]
        refine ⟨?_, ?_⟩
        · funext k; simp
        · funext j; simp
      · rintro ⟨h1, h2⟩
        have : (Q.query i ω).2 (party (b, e)) ∘ Fin.cast (hQ b e).symm = w := by
          rw [hqω, h1, h2, sub_add_cancel, Fin.append_castAdd_natAdd]
        funext x
        have := congrFun this (Fin.cast (hQ b e) x)
        simpa [hw] using this
    set g : P.Seed → Bits A := fun ω₀ =>
      (fun j => w (Fin.natAdd (P.qlen b) j)) - e • c (P.query i ω₀).1 with hg
    have hc1 : (univ.filter fun ω => (Q.query i ω).2 (party (b, e)) = q').card =
        (univ.filter fun p : P.Seed × Bits A =>
          (P.query i p.1).2 b = (fun k => w (Fin.castAdd A k)) ∧ p.2 = g p.1).card := by
      rw [Finset.filter_congr (fun ω _ => hiff ω)]
      exact Finset.card_equiv seed (by simp [hg])
    have hc2 : (univ.filter fun p : P.Seed × Bits A =>
          (P.query i p.1).2 b = (fun k => w (Fin.castAdd A k)) ∧ p.2 = g p.1).card =
        (univ.filter fun ω₀ => (P.query i ω₀).2 b = fun k => w (Fin.castAdd A k)).card := by
      refine Finset.card_nbij' Prod.fst (fun ω₀ => (ω₀, g ω₀)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
        exact hp.1
      · intro ω₀ hω; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
        exact ⟨hω, trivial⟩
      · intro p hp; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp
        exact Prod.ext rfl hp.2.symm
      · intro ω₀ _; rfl
    have hU' := hU b i (fun k => w (Fin.castAdd A k))
    rw [hc1, hc2, Fintype.card_congr seed, Fintype.card_prod]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hU' ⊢
    rw [hQ b e, pow_add, ← hU']
    ring

/-- Checks that the two frozen statements compose: every hypothesis of part (b) of
`lem_smooth_code_compile` is supplied by the conclusions of `lem_doubling_compile` through
`doubling_compile_fits_smooth`, giving an exact, perfectly smooth four-query decoder for the code
`(q, m) ↦ ⟨m, Ans(q)⟩` indexed by `Bits (Qd + A)`. Catches a hypothesis of part (b), such as
the query length, the one-bit answer or the uniformity condition, in a form that the doubling
statement does not supply. -/
example (hd : Statements.lem_doubling_compile) (hsc : Statements.lem_smooth_code_compile)
    {n : ℕ} (hn : 2 ≤ n) (P : PIRScheme n 2) (hP : P.Correct (pirTask n))
    (hpriv : P.TPrivate 1) (hlin : P.LinearAnswers) (hU : P.UniformQueries)
    {A : ℕ} (hA : ∀ b, P.alen b = A) (c : P.State → Bits A)
    (hrec : ∀ (st : P.State) (x : (b : Fin 2) → Bits (P.alen b)),
      P.reconstruct st x = ∑ b, ∑ j, c st (Fin.cast (hA b) j) * x b j)
    {Qd : ℕ} (hq : ∀ b, P.qlen b = Qd) (Ans : Bits n → Bits Qd → Bits A)
    (hans : ∀ b db qu,
      P.answer b db qu = Ans db (qu ∘ Fin.cast (hq b).symm) ∘ Fin.cast (hA b)) :
    ∃ d : XorDecoder (fun db (q : Bits (Qd + A)) =>
        ∑ j, q (Fin.natAdd Qd j) * Ans db (fun k => q (Fin.castAdd A k)) j)
        4 (by omega) (by decide) inferInstance,
      d.Exact ∧ d.PerfectlySmooth := by
  obtain ⟨Q, hQc, hQp, hQx, hQl, hcom, hunif⟩ :=
    doubling_compile_fits_smooth hd hn P hP hpriv hA c hrec hq Ans hans
  obtain ⟨-, -, d, hd, hs, -⟩ :=
    (hsc n 4 Q hn (by decide) hQc hQp (hQl hlin) hQx).2 _ _ hcom (hunif hU)
  exact ⟨d, hd, hs⟩

/-- Both original servers return the database. The target position is the coefficient
of the first answer, and the second answer has coefficient zero. -/
private abbrev doublingInput : PIRScheme 2 2 where
  Seed := Unit
  State := Fin 2
  qlen := fun _ => 0
  alen := fun _ => 2
  query := fun i _ => (i, fun _ => 0)
  answer := fun _ db _ => db
  reconstruct := fun i ans => ans 0 i

/-- Servers 0 and 2 receive the same mask. Only server 1's query is translated. -/
private abbrev sharedDoubled : PIRScheme 2 4 where
  Seed := Bits 2
  State := Unit
  qlen := fun _ => 2
  alen := fun _ => 1
  query := fun i m => ((), fun b => if b = 1 then m + Pi.single i 1 else m)
  answer := fun _ db q _ => dotProduct q db
  reconstruct := fun _ a => ∑ b, a b 0

/-- A single two-bit mask cannot be relabeled as two independent two-bit masks. -/
example : ¬ Nonempty (sharedDoubled.Seed ≃
    doublingInput.Seed × ((b : Fin 2) → Bits (doublingInput.alen b))) := by
  rintro ⟨seed⟩
  have h := Fintype.card_congr seed
  simp at h

/-- A two-server scheme with no queries, whose one-bit answers are the first record. -/
private abbrev oneBitInput : PIRScheme 2 2 where
  Seed := Unit
  State := Unit
  qlen := fun _ => 0
  alen := fun _ => 1
  query := fun _ _ => ((), fun _ => 0)
  answer := fun _ db _ => fun _ => db 0
  reconstruct := fun _ x => x 0 0

/-- The seed has the size of two independent one-bit masks, but all four servers receive
the first mask only. -/
private abbrev paddedShared : PIRScheme 2 4 where
  Seed := Bits 1 × Bits 1
  State := Unit
  qlen := fun _ => 1
  alen := fun _ => 1
  query := fun _ ω => ((), fun _ => ω.1)
  answer := fun _ _ _ _ => 0
  reconstruct := fun _ a => ∑ b, a b 0

/-- The seed count admits a relabeling as two independent masks, so the shared mask is
excluded by the query equation of the independent-mask branch of `lem_doubling_compile` and not by the seed count. -/
example : Nonempty (paddedShared.Seed ≃
    oneBitInput.Seed × ((b : Fin 2) → Bits (oneBitInput.alen b))) :=
  ⟨Fintype.equivOfCardEq (by simp)⟩

/-- Whatever the server labels, reconstruction coefficients and seed relabeling, the query
equation fails: on the seed whose masks are `1` at server `0` and `0` at server `1`, the
servers `(0, 0)` and `(1, 0)` would have to receive different bits, but they receive the
same mask. -/
example : ¬ ∃ (party : Fin 2 × F2 ≃ Fin 4)
    (c : oneBitInput.State → (b : Fin 2) → Bits (oneBitInput.alen b))
    (hQ : ∀ b e, paddedShared.qlen (party (b, e)) = oneBitInput.qlen b + oneBitInput.alen b)
    (seed : paddedShared.Seed ≃ oneBitInput.Seed × ((b : Fin 2) → Bits (oneBitInput.alen b))),
    ∀ i ω b e,
      let (st, q) := oneBitInput.query i (seed ω).1
      (paddedShared.query i ω).2 (party (b, e)) ∘ Fin.cast (hQ b e).symm =
        Fin.append (q b) ((seed ω).2 b + e • c st b) := by
  rintro ⟨party, c, hQ, seed, h⟩
  let ω := seed.symm ((), fun b _ => if b = 0 then 1 else 0)
  have k0 := congrFun (h 0 ω 0 0) 0
  have k1 := congrFun (h 0 ω 1 0) 0
  have hω : (seed ω).2 = fun b _ => if b = 0 then 1 else 0 := by
    simp [ω]
  simp only [zero_smul, add_zero, Function.comp_apply] at k0 k1
  rw [hω] at k0 k1
  have app (q : Fin 0 → F2) (v : Fin 1 → F2) : Fin.append q v (0 : Fin (0 + 1)) = v 0 :=
    Fin.append_right q v 0
  change ω.1 _ = _ at k0
  change ω.1 _ = _ at k1
  rw [app] at k0 k1
  simp only [ite_true, show ¬ ((1 : Fin 2) = 0) from by decide, ite_false] at k0 k1
  exact one_ne_zero (k0.symm.trans k1)

private abbrev cyclicInput : PIRScheme 2 3 where
  Seed := Unit
  State := Fin 2
  qlen := fun _ => 0
  alen := ![2, 0, 0]
  query := fun i _ => (i, fun _ => 0)
  answer := fun b db _ j => if hb : b = 0 then db (Fin.cast (by rw [hb]; rfl) j) else 0
  reconstruct := fun i a => a 0 i

/-- Translate the first query by a fixed nonzero vector and undo that translation in its
answer. Server 2 still receives the unmodified mask. -/
private abbrev translatedCyclic : PIRScheme 2 3 where
  Seed := Bits 2
  State := Unit
  qlen b := cyclicInput.qlen b + cyclicInput.qlen (b + 1) +
    cyclicInput.alen b + cyclicInput.alen (b + 1)
  alen := fun _ => 1
  query := fun i m => ((), fun b =>
    if hb : b = 0 then (m + Pi.single i 1 + Pi.single 0 1) ∘ Fin.cast (by rw [hb]; rfl)
    else if hb : b = 2 then m ∘ Fin.cast (by rw [hb]; rfl) else 0)
  answer := fun b db q _ =>
    if hb : b = 0 then dotProduct (q ∘ Fin.cast (by rw [hb]; rfl) + Pi.single 0 1) db
    else if hb : b = 2 then dotProduct (q ∘ Fin.cast (by rw [hb]; rfl)) db else 0
  reconstruct := fun _ a => ∑ b, a b 0

/-- At target zero and zero mask, server 2 fixes the first mask to zero. The first
reconstruction coefficient is one, so the required first query bit is one as well. -/
example : ¬ ∃ (c : cyclicInput.State → (b : Fin 3) → Bits (cyclicInput.alen b))
    (seed : translatedCyclic.Seed ≃ cyclicInput.Seed × ((b : Fin 3) → Bits (cyclicInput.alen b))),
    (∀ st x, cyclicInput.reconstruct st x = ∑ b, dotProduct (c st b) (x b)) ∧
    ∀ i ω b,
      let (st, q) := cyclicInput.query i (seed ω).1
      (translatedCyclic.query i ω).2 b =
        Fin.append (Fin.append (Fin.append (q b) (q (b + 1))) (c st b + (seed ω).2 b))
          ((seed ω).2 (b + 1)) := by
  rintro ⟨c, seed, hRec, hQuery⟩
  let x (b : Fin 3) : Bits (cyclicInput.alen b) :=
    fun j => if hb : b = 0 then (Pi.single 0 (1 : F2) : Bits 2) (Fin.cast (by rw [hb]; rfl) j)
      else 0
  have hCoeff := hRec 0 x
  rw [Fin.sum_univ_three] at hCoeff
  change (1 : F2) = c 0 0 (0 : Fin 2) * 1 + c 0 0 (1 : Fin 2) * 0 + 0 + 0 at hCoeff
  simp only [mul_one, mul_zero, add_zero] at hCoeff
  have hMask := congrFun (hQuery 0 0 2) (0 : Fin 2)
  change (0 : F2) = (seed 0).2 0 (0 : Fin 2) at hMask
  have hFirst := congrFun (hQuery 0 0 0) (0 : Fin 2)
  change (0 : F2) = c 0 0 (0 : Fin 2) + (seed 0).2 0 (0 : Fin 2) at hFirst
  rw [← hCoeff, ← hMask, add_zero] at hFirst
  exact zero_ne_one hFirst

end DesignPIR.Sanity
