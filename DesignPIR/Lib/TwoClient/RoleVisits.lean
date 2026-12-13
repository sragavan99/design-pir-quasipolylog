import DesignPIR.Lib.TwoClient.Traversal
import DesignPIR.Lib.TwoClient.Visits
import DesignPIR.Lib.TwoClient.MessageFunctions

/-! Loop invariants for the query translation and the answer accumulation. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM DesignPIR.WordRAM

/-- The number of words occupied by either query or the seed. -/
def queryWords (W n : ℕ) : ℕ :=
  RamKit.packedWordCount W (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))

/-- The number of words occupied by either answer. -/
def answerWords (W n : ℕ) : ℕ :=
  RamKit.packedWordCount W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))

theorem length_pack_query {W n : ℕ} (hW : 0 < W)
    (xs : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))) :
    (pack W xs).length = queryWords W n := RamKit.length_pack hW xs

theorem length_pack_answer {W n : ℕ} (hW : 0 < W)
    (xs : Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))) :
    (pack W xs).length = answerWords W n := RamKit.length_pack hW xs

/-- Query traversal starts its scratch array right after two separately packed queries. -/
def queryContext {n : ℕ} (W : ℕ) (i : Fin n) : TraversalContext :=
  ⟨lagrangeWidth (firstTreeStage n), lagrangeQueryCap (firstTreeStage n),
   3 + 2 * queryWords W n, i.val⟩

/-- Reconstruction places its scratch array after the packed seed and both packed answers. -/
def reconstructContext {n : ℕ} (W : ℕ) (i : Fin n) : TraversalContext :=
  ⟨lagrangeWidth (firstTreeStage n), firstTreeStage n,
   3 + queryWords W n + 2 * answerWords W n, i.val⟩

/-- The original seed occupies the first payload block. The second payload block contains
the translated prefix of its query. -/
def QueryInvariant {n : ℕ} (W : ℕ) (i : Fin n)
    (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (r : ℕ) (p : TablePayload) : Prop :=
  p.second = 3 + queryWords W n ∧ p.qWords = queryWords W n ∧
  Block.HoldsList 3 (pack W seed) p.mem ∧
  Block.HoldsList (3 + queryWords W n) (pack W (queryPrefix i seed r)) p.mem

/-- The two answer payload blocks retain their input values. The accumulator is the XOR of
the selected entries of the tables before the current rank. -/
def ReconstructInvariant {n : ℕ} (W : ℕ) (i : Fin n)
    (answers : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))))
    (r : ℕ) (p : TablePayload) : Prop :=
  p.first = 3 + queryWords W n ∧ p.second = 3 + queryWords W n + answerWords W n ∧
  p.acc = (reconstructPrefix i answers r).val ∧
  Block.HoldsList (3 + queryWords W n) (pack W (answers 0)) p.mem ∧
  Block.HoldsList (3 + queryWords W n + answerWords W n) (pack W (answers 1)) p.mem

/-- The observed payload contains any complete list that precedes the traversal scratch. -/
theorem holds_list_table_payload_mem_iff {start base : ℕ} {xs : List ℕ} {x : Data 48}
    (hEnd : start + xs.length ≤ base) :
    Block.HoldsList start xs (tablePayload base x).mem ↔ Block.HoldsList start xs x.mem := by
  have heq (a : ℕ) (ha : a < start + xs.length) :
      (tablePayload base x).mem a = x.mem a := by
    simp only [tablePayload, ite_eq_left (ha.trans_le hEnd)]
  exact ⟨fun h => h.frame (fun a _ ha => (heq a ha).symm),
         fun h => h.frame (fun a _ ha => heq a ha)⟩

theorem query_visit_spec {n W : ℕ} (i : Fin n)
    (seed : Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))))
    (hW : 0 < W) (hfAddr : Fits W (queryContext W i).base) (hfLength : Fits W (queryContext W i).length) :
    TableVisitSpec (queryContext W i) W 21 queryVisitCode (QueryInvariant W i seed) := by
  let c := queryContext W i
  let q := queryWords W n
  intro x u hx hs hSel hp
  let r := c.rank u
  let j : Fin (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))) :=
    selectedIndex (cap := lagrangeQueryCap (firstTreeStage n)) i u
  let xs := queryPrefix i seed r
  obtain ⟨hSecond, hWords, hOrig, hPrefix⟩ := hp
  change x.regs 26 = 3 + q at hSecond
  change x.regs 27 = q at hWords
  have hSelected : j.val = c.selected x u := by
    have hh := selected_index_val (cap := lagrangeQueryCap (firstTreeStage n)) i u hs.array
    change j.val = c.offset u + recordProjection c.target c.base x.mem (x.regs 18) at hh
    rw [hs.array.1] at hh
    exact hh
  have hfI : Fits W j.val := hSelected ▸ (c.selected_lt_length x u).trans hfLength
  have hlLeft : (pack W seed).length = q := length_pack_query hW seed
  have hlRight : (pack W xs).length = q := length_pack_query hW xs
  have hBase : c.base = 3 + 2 * q := rfl
  have hFitLeft : 3 + (pack W seed).length ≤ c.base := by rw [hlLeft, hBase]; omega
  have hFitRight : 3 + q + (pack W xs).length ≤ c.base := by rw [hlRight, hBase]; omega
  have hOrig' := (holds_list_table_payload_mem_iff hFitLeft).1 hOrig
  have hPrefix' : Block.HoldsList (x.regs 26) (pack W xs) x.mem := by
    rw [hSecond]
    exact (holds_list_table_payload_mem_iff hFitRight).1 hPrefix
  have hPos : j.val / W < q := (RamKit.div_lt_pack_length hW xs j).trans_le hlRight.le
  have hPosBound : x.regs 26 + j.val / W < c.base := by rw [hSecond, hBase]; omega
  obtain ⟨y, he, hPack, hMem⟩ := query_visit_code_exec x xs j hW hx.one
    (hSel.trans hSelected.symm) hfI hPrefix' (hPosBound.trans hfAddr)
  have regsY : c.Registers y := ⟨(he.regs_eq (by decide)).trans hx.target,
    (he.regs_eq (by decide)).trans hx.base, (he.regs_eq (by decide)).trans hx.width,
    (he.regs_eq (by decide)).trans hx.length, (he.regs_eq (by decide)).trans hx.one⟩
  have hSize : y.regs 18 = x.regs 18 := he.regs_eq (by decide)
  have arrayY : c.ArrayState y u := by
    refine ⟨(he.regs_eq (by decide)).trans hs.offset, hSize.trans hs.array.1, ?_⟩
    intro a ha
    rw [hMem _ (by omega)]
    exact hs.array.2 a (hSize ▸ ha)
  have hOrigY : Block.HoldsList 3 (pack W seed) y.mem :=
    hOrig'.frame (fun a _ ha => hMem a (by
      rw [hlLeft] at ha
      rw [hSecond]
      exact Nat.ne_of_lt (ha.trans_le (Nat.le_add_right (3 + q) (j.val / W)))))
  have hPrefixY : Block.HoldsList (3 + q) (pack W (queryPrefix i seed (r + 1))) y.mem := by
    have hStep : queryPrefix i seed (r + 1) = Function.update xs j (xs j + 1) :=
      query_prefix_succ i seed u
    rw [hStep]
    simpa only [hSecond] using hPack
  refine ⟨y, he.within, regsY, arrayY, ?_⟩
  exact ⟨(he.regs_eq (by decide)).trans hSecond, (he.regs_eq (by decide)).trans hWords,
    (holds_list_table_payload_mem_iff hFitLeft).2 hOrigY,
    (holds_list_table_payload_mem_iff (by
      rw [length_pack_query hW, hBase]
      omega)).2 hPrefixY⟩

theorem reconstruct_visit_spec {n W : ℕ} (i : Fin n)
    (answers : Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))))
    (hW : 0 < W) (hfAddr : Fits W (reconstructContext W i).base)
    (hfLength : Fits W (reconstructContext W i).length) :
    TableVisitSpec (reconstructContext W i) W 18 reconstructVisitCode
      (ReconstructInvariant W i answers) := by
  let c := reconstructContext W i
  let q := queryWords W n
  let a := answerWords W n
  intro x u hx hs hSel hp
  let r := c.rank u
  let j : Fin (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) :=
    selectedIndex (cap := firstTreeStage n) i u
  obtain ⟨hFirst, hSecond, hAcc, hLeft, hRight⟩ := hp
  change x.regs 25 = 3 + q at hFirst
  change x.regs 26 = 3 + q + a at hSecond
  change x.regs 24 = (reconstructPrefix i answers r).val at hAcc
  have hBase : c.base = 3 + q + 2 * a := rfl
  have hSelected : j.val = c.selected x u := by
    have hh := selected_index_val (cap := firstTreeStage n) i u hs.array
    change j.val = c.offset u + recordProjection c.target c.base x.mem (x.regs 18) at hh
    rw [hs.array.1] at hh
    exact hh
  have hfI : Fits W j.val := hSelected ▸ (c.selected_lt_length x u).trans hfLength
  have hlLeft : (pack W (answers 0)).length = a := length_pack_answer hW _
  have hlRight : (pack W (answers 1)).length = a := length_pack_answer hW _
  have hFitLeft : 3 + q + (pack W (answers 0)).length ≤ c.base := by rw [hlLeft, hBase]; omega
  have hFitRight : 3 + q + a + (pack W (answers 1)).length ≤ c.base := by rw [hlRight, hBase]; omega
  have hLeft' : Block.HoldsList (x.regs 25) (pack W (answers 0)) x.mem := by
    rw [hFirst]
    exact (holds_list_table_payload_mem_iff hFitLeft).1 hLeft
  have hRight' : Block.HoldsList (x.regs 26) (pack W (answers 1)) x.mem := by
    rw [hSecond]
    exact (holds_list_table_payload_mem_iff hFitRight).1 hRight
  have hPos : j.val / W < a := (RamKit.div_lt_pack_length hW (answers 0) j).trans_le hlLeft.le
  have hfLeft : Fits W (x.regs 25 + j.val / W) := hfAddr.of_le (by rw [hFirst, hBase]; omega)
  have hfRight : Fits W (x.regs 26 + j.val / W) := hfAddr.of_le (by rw [hSecond, hBase]; omega)
  have hAccBit : x.regs 24 < 2 := by rw [hAcc]; exact ZMod.val_lt _
  obtain ⟨y, he, hMem, hOut⟩ := reconstruct_visit_code_exec x (answers 0) (answers 1) j
    hW hAccBit (hSel.trans hSelected.symm) hfI hLeft' hRight' hfLeft hfRight
  have regsY : c.Registers y := ⟨(he.regs_eq (by decide)).trans hx.target,
    (he.regs_eq (by decide)).trans hx.base, (he.regs_eq (by decide)).trans hx.width,
    (he.regs_eq (by decide)).trans hx.length, (he.regs_eq (by decide)).trans hx.one⟩
  have arrayY : c.ArrayState y u := by
    refine ⟨(he.regs_eq (by decide)).trans hs.offset, ?_⟩
    rw [he.regs_eq (i := 18) (by decide), hMem]
    exact hs.array
  have hAccY : y.regs 24 = (reconstructPrefix i answers (r + 1)).val := by
    have hStep : reconstructPrefix i answers (r + 1) =
        reconstructPrefix i answers r + (answers 0 j + answers 1 j) :=
      reconstruct_prefix_succ i answers u
    rw [hOut, hAcc, hStep, ← add_assoc, f2_add_val_eq_xor, f2_add_val_eq_xor]
  have hPayloadMem : (tablePayload c.base y).mem = (tablePayload c.base x).mem := by
    simp only [tablePayload, hMem]
  refine ⟨y, he.within, regsY, arrayY, ?_⟩
  exact ⟨(he.regs_eq (by decide)).trans hFirst, (he.regs_eq (by decide)).trans hSecond,
    hAccY, hPayloadMem.symm ▸ hLeft, hPayloadMem.symm ▸ hRight⟩

end DesignPIR.Lib.TwoClient
