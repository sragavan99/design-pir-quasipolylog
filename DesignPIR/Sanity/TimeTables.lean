import DesignPIR.Defs.TimeTables
import DesignPIR.Defs.AddressBoundedRAM
import DesignPIR.Sanity.WordRAM

/-! # Small table and record lists for “Running times” -/

namespace DesignPIR.Sanity

open Cslib.WordRAM DesignPIR.WordRAM.Sanity

/-- The only contributing letter word is `(1, 0)`, and the two `Φ` tables select the
summary tuple `(0, 1)` for that word. -/
private def twoLetterTables : Bits (2 ^ 2) × (Fin 2 → Bits (2 ^ 1 * 2)) :=
  (![0, 1, 0, 0], ![![0, 1, 0, 0], ![0, 0, 1, 0]])

example : tabulateInput (d := 2) (q := 2) (μ := 1) 3 twoLetterTables =
    [2, 2, 1, 2, 0, 2, 0, 4, 0] := by decide

/-- Exchanging the two separately packed `Φ` tables changes the input. -/
example : tabulateInput (d := 2) (q := 2) (μ := 1) 3 twoLetterTables ≠
    [2, 2, 1, 2, 0, 4, 0, 2, 0] := by decide

example : tabulateResult (d := 2) (q := 2) (μ := 1) twoLetterTables = ![0, 0, 1, 0] := by decide

/-- Using the first summary as the high digit would set the result bit at index `1`. -/
example : tabulateResult (d := 2) (q := 2) (μ := 1) twoLetterTables 1 ≠ 1 := by decide

/-- The statement's `n` for this table shape: `4 + 8 + 4 = 16`. -/
example : 2 ^ 2 + 2 * (2 ^ 1 * 2) + 2 ^ (1 * 2) = 16 := by decide

/-- At that size the halt step rules out a zero allowance at an admitted width. -/
example {r B : ℕ} (p : Program Basis.standard r) :
    ¬ WordRAM.RunsWithinAddressBound p 16 B (tabulateInput (d := 2) (q := 2) (μ := 1))
      (fun W tables => WordRAM.pack W (tabulateResult tables)) 0 := by
  intro h
  let W := 16 + B
  obtain ⟨hFit, hTime, _⟩ := h W W.lt_two_pow_self.le
  obtain ⟨m, ⟨_, steps, _, _, _, _, _, rfl⟩, hm⟩ := hTime twoLetterTables W rfl (hFit _)
  change steps + 1 ≤ 0 at hm
  omega

/-- Seven singleton-letter blocks with one-bit summaries have fifteen input
bits. At four-bit words the input fits and the 128-bit output takes 32 words. -/
example : InputFits 4 (tabulateInput (d := 7) (q := 1) (μ := 1) 4 (0, 0)) := by decide

example {r time : ℕ} (p : Program Basis.standard r) :
    ¬ WordRAM.RunsWithinAddressBound p 15 1 (tabulateInput (d := 7) (q := 1) (μ := 1))
      (fun W tables => WordRAM.pack W (tabulateResult tables)) time := by
  intro h
  obtain ⟨hFit, hTime, _⟩ := h 4 (by decide)
  obtain ⟨_, ⟨_, _, address, _, _, _, hfit, _⟩, _⟩ := hTime (0, 0) 4 rfl (hFit _)
  simp only [Fits, WordRAM.pack, List.length_ofFn] at hfit
  change address + 32 < 16 at hfit
  omega

/-- Counting the output gives size `143`. Width four then fails the admission condition
even with zero address allowance. -/
example : 1 ^ 7 + 7 * (2 ^ 1 * 1) + 2 ^ (1 * 7) = 143 ∧ ¬ (143 ≤ 2 ^ 4) := by decide

example : InputFits 16 (tabulateInput (d := 7) (q := 1) (μ := 1) 16 (0, 0)) := by decide

example : (WordRAM.pack 16 (tabulateResult (d := 7) (q := 1) (μ := 1) (0, 0))).length = 8 := by
  decide

private def smallRecordBits (i : Fin 3) : Bits (lagrangeWidth 2) :=
  ![if i = 1 then 1 else 0, if i = 2 then 1 else 0, 0, 0, 0, 0, 0]

private def smallRecord : Fin 3 ↪ Bits (lagrangeWidth 2) :=
  ⟨smallRecordBits, by
    change ∀ i j : Fin 3, smallRecordBits i = smallRecordBits j → i = j
    decide⟩

private def smallLabels : TruncationLabels 2 1 where
  count := 1
  path _ :=
    { answerSet := {(0 : Fin 7)}
      sharedPositions := {(0 : Fin 7)}
      terminalEmbedding := fun ν =>
        ⟨fun p => ⟨p.val + 1 + 3 * ν.val, by
          have hp : p.val < 3 := p.isLt
          have hν : ν.val < 2 := ν.isLt
          change p.val + 1 + 3 * ν.val < 7
          omega⟩,
        fun p p' same => Fin.ext (by
          have h := congrArg Fin.val same
          change p.val + 1 + 3 * ν.val = p'.val + 1 + 3 * ν.val at h
          omega)⟩
      terminalAnswerSet := fun _ => ∅ }

/-- Only records with a one in the database occur in the root list. -/
example : (treeArrayRootList smallRecord (![0, 1, 1] : Bits 3)).map (List.ofFn ∘ Prod.snd) =
    [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]] := by decide

example : ((), smallRecord 0) ∉ treeArrayRootList smallRecord (![0, 1, 1] : Bits 3) := by decide

/-- The first entry retains the shared letter `1`, and the second has its `1` in the first
terminal word. The third child letter is padding. -/
example : (treeArrayChildList 0 smallLabels (treeArrayRootList smallRecord (![0, 1, 1] : Bits 3))).map
    (fun (c, z) =>
      (c.2.1.val, c.2.2 ⟨(0 : Fin 7), Finset.mem_singleton_self (0 : Fin 7)⟩,
        List.ofFn (List.ofFn ∘ z))) =
      [(0, 1, [[0, 0, 0], [0, 0, 0], [0, 0, 0]]), (0, 0, [[1, 0, 0], [0, 0, 0], [0, 0, 0]])] := by
  decide

/-- Reversing the two real blocks would move the second entry's terminal one to the right. -/
example : (treeArrayChildList 0 smallLabels
    (treeArrayRootList smallRecord (![0, 1, 1] : Bits 3))).map (fun (_, z) => List.ofFn (List.ofFn ∘ z)) ≠
      [[[0, 0, 0], [0, 0, 0], [0, 0, 0]], [[0, 0, 0], [1, 0, 0], [0, 0, 0]]] := by decide

/-- Equal parent occurrences contribute twice to the same child entry. -/
example : (treeArrayChildList 0 smallLabels [((), smallRecord 2), ((), smallRecord 2)]).length = 2 := by
  decide

open Classical in
private noncomputable def smallRootTask :
    PolynomialSelectorTask (Bits 3) F2 (Fin (lagrangeWidth 2)) Unit Unit (lagrangeWidth 2) where
  arityPositive := by decide
  arrays db _ z := ∑ i, if smallRecord i = z then db i else 0
  selectors x _ := pointSelectors x
  coefficients _ _ := 1

private noncomputable def smallRootPath : TreeArrayPath 3 2 1 2 1 smallRootTask 0 :=
  .root smallRecord smallRootTask (fun _ _ => rfl)

example : (smallRootPath.entries (![0, 1, 1] : Bits 3)).map (List.ofFn ∘ Prod.snd) =
    [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0]] := by decide

example : ((), smallRecord 0) ∉ smallRootPath.entries (![0, 1, 1] : Bits 3) := by decide

/-- Occurrence counts in the root list: one for a record whose bit is `1`, none for a record
whose bit is `0`. A record listed twice has count `2`, whose parity is `0`. -/
example : (smallRootPath.entries (![0, 1, 1] : Bits 3)).count ((), smallRecord 1) = 1 := by decide

example : (smallRootPath.entries (![0, 1, 1] : Bits 3)).count ((), smallRecord 0) = 0 := by decide

example : ((([((), smallRecord 2), ((), smallRecord 2)] :
    List (Unit × Bits (lagrangeWidth 2))).count ((), smallRecord 2) : ℕ) : F2) = 0 := by decide

open Finset in
/-- `lem:tree-arrays` at a root: the zero-extended root array is the parity of the occurrences
in `L₀`. -/
private theorem tree_arrays_root {n J jStar : ℕ} (instB : BEq (Unit × (Fin (lagrangeWidth J) → F2)))
    [LawfulBEq (Unit × (Fin (lagrangeWidth J) → F2))]
    (record : Fin n ↪ Bits (lagrangeWidth J))
    (task : PolynomialSelectorTask (Bits n) F2 (Fin (lagrangeWidth J)) Unit Unit (lagrangeWidth J))
    (harray : ∀ db z, task.arrays db () z = ∑ i, if record i = z then db i else 0)
    (hD : lagrangeWidth J ≤ lagrangeWidth J) (db : Bits n) (z : Fin (lagrangeWidth J) → F2) :
    padArray hD (0 : F2) (task.arrays db ()) z =
      (((TreeArrayPath.root (jStar := jStar) record task harray).entries db).count ((), z) :
        F2) := by
  have hpad : padArray hD (0 : F2) (task.arrays db ()) z = task.arrays db () z := by
    unfold padArray
    rw [ite_eq_left (fun p => absurd p.isLt (by simp))]
    rfl
  rw [hpad, harray]
  simp only [TreeArrayPath.entries, treeArrayRootList]
  rw [List.count_eq_countP, List.countP_filterMap]
  have hsum : (∑ i, if record i = z then db i else (0 : F2)) =
      ∑ i, if (db i = 1 ∧ record i = z) then (1 : F2) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hr : record i = z
    · have h01 : ∀ b : F2, b = 0 ∨ b = 1 := by decide
      rcases h01 (db i) with h | h <;> simp [hr, h]
    · simp [hr]
  rw [hsum, Finset.sum_boole]
  have hpred : (fun a => (Option.map (fun x => x == ((), z))
      (if db a = 1 then some ((), record a) else none)).getD false) =
      fun a => decide (db a = 1 ∧ record a = z) := by
    funext a
    by_cases h : db a = 1
    · simp only [h, ite_true, Option.map_some, Option.getD_some, true_and]
      rw [Bool.eq_iff_iff, beq_iff_eq]; simp
    · simp [h]
  have hcount : ∀ (p : Fin n → Prop) [DecidablePred p],
      List.countP (fun a => decide (p a)) (List.finRange n) = #{x | p x} := by
    intro p _
    rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
    simp [List.countP_eq_length_filter]
  rw [hpred, hcount]

/-- The root identity on the small path, at the record of a `1` bit and at that of a `0` bit. -/
example : padArray le_rfl (0 : F2) (smallRootTask.arrays (![0, 1, 1] : Bits 3) ()) (smallRecord 1) =
    ((smallRootPath.entries (![0, 1, 1] : Bits 3)).count ((), smallRecord 1) : F2) :=
  tree_arrays_root _ smallRecord smallRootTask (fun _ _ => rfl) le_rfl _ _

example : padArray le_rfl (0 : F2) (smallRootTask.arrays (![0, 1, 1] : Bits 3) ()) (smallRecord 0) =
    ((smallRootPath.entries (![0, 1, 1] : Bits 3)).count ((), smallRecord 0) : F2) :=
  tree_arrays_root _ smallRecord smallRootTask (fun _ _ => rfl) le_rfl _ _

end DesignPIR.Sanity
