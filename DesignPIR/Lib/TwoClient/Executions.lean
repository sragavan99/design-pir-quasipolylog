import DesignPIR.Lib.TwoClient.RoleVisits
import DesignPIR.Lib.TwoClient.Budget
import DesignPIR.Lib.TwoMain.ClientMessageLayout
import DesignPIR.Lib.TwoMain.ClientInputs
import CslibFrontier.Computability.WordRAM.InputArray

/-! Compile the two complete client message executions with the absolute client allowance. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM DesignPIR.WordRAM

private theorem pack_all_two {W : ℕ} {len : Fin 2 → ℕ} (xs : (b : Fin 2) → Bits (len b)) :
    packAll W xs = pack W (xs 0) ++ pack W (xs 1) := by
  change pack W (xs 0) ++ (pack W (xs 1) ++ []) = _
  rw [List.append_nil]

private theorem pack_all_two_length {W q : ℕ} {len : Fin 2 → ℕ}
    (xs : (b : Fin 2) → Bits (len b))
    (hleft : (pack W (xs 0)).length = q) (hright : (pack W (xs 1)).length = q) :
    (packAll W xs).length = 2 * q := by
  rw [pack_all_two, List.length_append, hleft, hright, two_mul]

private structure MessageWordBounds (W n : ℕ) : Prop where
  db : Fits W n
  query : Fits W (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))
  answer : Fits W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))
  queryScratch : Fits W (3 + 2 * queryWords W n + lagrangeWidth (firstTreeStage n) + 1)
  recScratch : Fits W (3 + queryWords W n + 2 * answerWords W n + lagrangeWidth (firstTreeStage n) + 1)

private theorem message_word_bounds {W n : ℕ} (hW : 0 < W)
    (hfit : Fits W (clientSizesWordBound n)) : MessageWordBounds W n := by
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let Q := Fintype.card (TwoBuild.QueryCoord j)
  let A := Fintype.card (TwoBuild.AnswerCoord j)
  have hfit' : Fits W (max (2 * n) (max (j * j + 2) (2 * (w + 1) * (Q + A)))) := by
    simpa only [clientSizesWordBound, query_length_eq_card, answer_length_eq_card, j, w, Q, A] using hfit
  have hdb := hfit'.of_le ((show n ≤ 2 * n by omega).trans (le_max_left _ _))
  have hPayload := hfit'.of_le ((le_max_right _ _).trans (le_max_right _ _))
  have hScale : Q + A ≤ 2 * (w + 1) * (Q + A) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (Q + A)
      (show 1 ≤ 2 * (w + 1) by omega)
  have hQ := hPayload.of_le ((Nat.le_add_right Q A).trans hScale)
  have hA := hPayload.of_le ((Nat.le_add_left A Q).trans hScale)
  obtain ⟨hqBuf, haBuf⟩ := TwoMain.client_workspaces_le j
  have hq : queryWords W n ≤ Q := RamKit.packed_word_count_le hW Q
  have ha : answerWords W n ≤ A := RamKit.packed_word_count_le hW A
  refine ⟨hdb, hQ, hA, hPayload.of_le ?_, hPayload.of_le ?_⟩
  · exact (show 3 + 2 * queryWords W n + w + 1 ≤ 3 + 2 * Q + (w + 1) by omega).trans hqBuf
  · exact (show 3 + queryWords W n + 2 * answerWords W n + w + 1 ≤
      3 + Q + 2 * A + (w + 1) by omega).trans haBuf

private theorem stage_le_query_cap (J : ℕ) : J ≤ lagrangeQueryCap J := by
  cases J with
  | zero => exact Nat.zero_le _
  | succ j =>
    rw [lagrangeQueryCap, Nat.choose_succ_succ, Nat.choose_one_right]
    omega

private theorem client_message_steps_le {n size words cap : ℕ} (hn : 2 ≤ n)
    (hsize : size ≤ (TwoBuild.directScheme n).toPIRScheme.comm)
    (hwords : words ≤ size) (hcap : cap ≤ lagrangeQueryCap (firstTreeStage n)) :
    clientSizesSteps n + 38 + 7 * words + size * (25 * cap + 47) ≤
      clientBudget (firstTreeStage n) (TwoBuild.directScheme n).toPIRScheme.comm := by
  let J := firstTreeStage n
  let C := (TwoBuild.directScheme n).toPIRScheme.comm
  let k := lagrangeQueryCap J
  have hk : 1 ≤ k := by unfold k lagrangeQueryCap; omega
  have hC : 1 ≤ C := by
    change 1 ≤ (TwoBuild.directScheme n).toPIRScheme.comm
    rw [lagrange_comm_eq _ (TwoBuild.directScheme_isLagrange n),
      query_length_eq_card, answer_length_eq_card]
    have ht := (TwoMain.client_shift_bases_le J).1
    have hQ := Nat.one_le_two_pow.trans ht
    change 1 ≤ 2 * (Fintype.card (TwoBuild.QueryCoord J) + Fintype.card (TwoBuild.AnswerCoord J))
    omega
  have hScale : C ≤ C * k := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left C hk
  have hLimit : 1 ≤ C * k := hC.trans hScale
  have hw : words ≤ C * k := (hwords.trans hsize).trans hScale
  have hcap' : cap ≤ k := hcap
  have hArg : 25 * cap + 47 ≤ 72 * k := by omega
  have hloop : size * (25 * cap + 47) ≤ 72 * (C * k) := by
    calc
      _ ≤ C * (72 * k) := Nat.mul_le_mul hsize hArg
      _ = _ := by ac_rfl
  have hSetup : clientSizesSteps n + 30 ≤ 100 * C * k := by
    have h := TwoMain.client_sizes_steps_le hn
    unfold clientSizesSteps
    exact h
  rw [client_budget_eq, mul_assoc]
  change _ ≤ 1000 * (C * k)
  rw [mul_assoc] at hSetup
  omega

set_option maxHeartbeats 2000000 in
/-- The fixed query code translates the seed in every capped query table, within the
absolute client allowance. -/
theorem client_query_code_exec {n W : ℕ} (hn : 2 ≤ n) (hW : 0 < W)
    (hfit : Fits W (clientSizesWordBound n))
    (a : Fin n × Bits (TwoBuild.directScheme n).slen) :
    let P := TwoBuild.directScheme n
    let messages := packAll W (P.query a.1 a.2)
    ∃ y m, Exec W queryCode (.init (queryInput P W a)) y m ∧
      y.regs 29 = 2 ∧ outputList y.mem 2 = messages ∧ Fits W (2 + messages.length) ∧
      m + 1 ≤ clientBudget (firstTreeStage n) P.toPIRScheme.comm := by
  rcases a with ⟨i, seed⟩
  change Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))) at seed
  dsimp only
  let j := firstTreeStage n
  let Q := Fintype.card (TwoBuild.QueryCoord j)
  let q := queryWords W n
  let c := queryContext W i
  let input := queryInput (TwoBuild.directScheme n) W (i, seed)
  let x : Data 48 := .init input
  have hN : x.mem 1 = n := rfl
  have hi : x.mem 2 = i.val := rfl
  have hSeed : Block.HoldsList 3 (pack W seed) x.mem := by
    have h := Data.init_realizes_append (r := 48) [n, i.val] (pack W seed) []
    rw [List.append_nil] at h
    exact h
  have hFits := message_word_bounds hW hfit
  have hfTarget : Fits W i.val := i.isLt.trans hFits.db
  have hfBase : Fits W c.base := hFits.queryScratch.of_le (by change 3 + 2 * q ≤ _; omega)
  have hfScratch : Fits W (c.base + c.width + 1) := hFits.queryScratch
  have hfOne := Nat.one_lt_two_pow hW.ne'
  have hcLen : c.length = Q := query_length_eq_card _
  have hfLength : Fits W c.length := hcLen ▸ hFits.query
  obtain ⟨s, heS, hmS, _, _, hwS, hiS, hQS, _⟩ := TwoMain.client_setup_code_exec x hn hN hi hfit
  rw [query_length_eq_card] at hQS
  obtain ⟨v, heV, hmV, hwV, hiV, baseV, lenV, _, rightV, wordsV⟩ :=
    TwoMain.query_setup_code_exec s hW hQS hFits.query hfBase
  change v.regs 17 = c.base at baseV
  have hSeedWords : (pack W seed).length = q := length_pack_query hW seed
  have hBoth : Block.HoldsList 3 (pack W seed ++ pack W seed) v.mem := by
    change v.mem = ArrayCopy.copyPrefix s.mem 3 (3 + q) q at hmV
    rw [hmV, hmS, ← hSeedWords]
    exact TwoMain.holdsList_copy_adjacent hSeed
  obtain ⟨hOrig, hCopy⟩ := Block.holdsList_append_iff.1 hBoth
  have hCopy' : Block.HoldsList (3 + q) (pack W seed) v.mem := by simpa only [hSeedWords] using hCopy
  have hStart : QueryInvariant W i seed 0 (tablePayload c.base v) := by
    refine ⟨rightV, wordsV, (holds_list_table_payload_mem_iff
      (by rw [hSeedWords]; change 3 + q ≤ 3 + 2 * q; omega)).2 hOrig, ?_⟩
    rw [query_prefix_zero]
    exact (holds_list_table_payload_mem_iff
      (by rw [hSeedWords]; change 3 + q + q ≤ 3 + 2 * q; omega)).2 hCopy'
  obtain ⟨z, heZ, hFinal, _⟩ := traverse_tables_code_exec c v
    (query_visit_spec i seed hW hfBase hfLength) (hiV.trans hiS) baseV (hwV.trans hwS)
    (lenV.trans hcLen.symm) hfScratch hfTarget hfLength hfOne hStart
  obtain ⟨_, hqZ, hLeftZ, hRightZ⟩ := hFinal
  change z.regs 27 = q at hqZ
  have hRightFinal : Block.HoldsList (3 + q) (pack W (TwoBuild.clientQuery i seed 1))
      (tablePayload c.base z).mem := by
    change Block.HoldsList (3 + q) (pack W (queryPrefix i seed c.setCount))
      (tablePayload c.base z).mem at hRightZ
    have hFull : queryPrefix i seed c.setCount = TwoBuild.clientQuery i seed 1 :=
      query_prefix_full i seed
    exact hFull ▸ hRightZ
  have hLeftZ' := (holds_list_table_payload_mem_iff
    (by rw [hSeedWords]; change 3 + q ≤ 3 + 2 * q; omega)).1 hLeftZ
  have hRightZ' := (holds_list_table_payload_mem_iff
    (by rw [length_pack_query hW]; change 3 + q + q ≤ 3 + 2 * q; omega)).1 hRightFinal
  have hWords : Block.HoldsList 3
      (packAll W ((TwoBuild.directScheme n).query i seed)) z.mem := by
    rw [pack_all_two]
    change Block.HoldsList 3 (pack W (TwoBuild.clientQuery i seed 0) ++
      pack W (TwoBuild.clientQuery i seed 1)) z.mem
    rw [client_query_zero]
    exact hLeftZ'.append (by simpa only [hSeedWords] using hRightZ')
  have hWordsLen : (packAll W ((TwoBuild.directScheme n).query i seed)).length = 2 * q := by
    exact pack_all_two_length ((TwoBuild.directScheme n).query i seed)
      (length_pack_query hW (TwoBuild.clientQuery i seed 0))
      (length_pack_query hW (TwoBuild.clientQuery i seed 1))
  have hfOut : Fits W (2 + 2 * q) := hfBase.of_le (by change 2 + 2 * q ≤ 3 + 2 * q; omega)
  obtain ⟨y, outExec, outReg, hOutput⟩ := TwoMain.query_output_code_exec_list z hqZ hfOut hWordsLen hWords
  have hRun := heS.seq (heV.seq (heZ.seq outExec.within))
  obtain ⟨m, hm, hex⟩ := hRun
  refine ⟨y, m, hex, outReg, hOutput, ?_, ?_⟩
  · rwa [hWordsLen]
  · let C := (TwoBuild.directScheme n).toPIRScheme.comm
    have hComm : C = 2 * (Q + answerLength j) := by
      change (TwoBuild.directScheme n).toPIRScheme.comm = _
      rw [lagrange_comm_eq _ (TwoBuild.directScheme_isLagrange n), query_length_eq_card]
    have hQ : Q ≤ C := by rw [hComm]; omega
    have hq : q ≤ Q := RamKit.packed_word_count_le hW Q
    refine le_trans ?_ (client_message_steps_le (words := q) hn hQ hq
      (le_rfl : lagrangeQueryCap j ≤ lagrangeQueryCap j))
    rw [hcLen] at hm
    change m ≤ 4 + clientSizesSteps n + (7 * q + 16 +
      (Q * (21 + 25 * lagrangeQueryCap j + 26) + 7 + 3)) at hm
    rw [show 21 + 25 * lagrangeQueryCap j + 26 = 25 * lagrangeQueryCap j + 47 by omega] at hm
    omega

set_option maxHeartbeats 2000000 in
/-- The fixed reconstruction code returns the bit specified by the original two-server
scheme on every pair of answers, within its absolute client allowance. -/
theorem client_reconstruct_code_exec {n W : ℕ} (hn : 2 ≤ n) (hW : 0 < W)
    (hfit : Fits W (clientSizesWordBound n))
    (a : Fin n × Bits (TwoBuild.directScheme n).slen ×
      ((b : Fin 2) → Bits ((TwoBuild.directScheme n).alen b))) :
    let P := TwoBuild.directScheme n
    ∃ y m, Exec W reconstructCode (.init (reconstructInput P W a)) y m ∧
      y.regs 29 = 2 ∧ outputList y.mem 2 = [(P.reconstruct a.1 a.2.1 a.2.2).val] ∧
      m + 1 ≤ clientBudget (firstTreeStage n) P.toPIRScheme.comm := by
  rcases a with ⟨i, seed, answers⟩
  change Bits (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))) at seed
  change Fin 2 → Bits (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))) at answers
  dsimp only
  let j := firstTreeStage n
  let Q := Fintype.card (TwoBuild.QueryCoord j)
  let A := Fintype.card (TwoBuild.AnswerCoord j)
  let q := queryWords W n
  let a := answerWords W n
  let c := reconstructContext W i
  let input := reconstructInput (TwoBuild.directScheme n) W (i, seed, answers)
  let x : Data 48 := .init input
  have hN : x.mem 1 = n := rfl
  have hi : x.mem 2 = i.val := rfl
  have hSeedWords : (pack W seed).length = q := length_pack_query hW _
  have hLeftWords : (pack W (answers 0)).length = a := length_pack_answer hW _
  have hRightWords : (pack W (answers 1)).length = a := length_pack_answer hW _
  have hBoth : Block.HoldsList (3 + q) (pack W (answers 0) ++ pack W (answers 1)) x.mem := by
    have he := Data.init_realizes_append (r := 48) ([n, i.val] ++ pack W seed)
      (packAll W answers) []
    rw [List.append_nil, List.length_append, hSeedWords] at he
    rw [← pack_all_two]
    have hOffset : ([n, i.val] : List ℕ).length + q + 1 = 3 + q := by simp; omega
    rwa [hOffset, List.append_assoc] at he
  obtain ⟨hLeft, hRight⟩ := Block.holdsList_append_iff.1 hBoth
  have hRight' : Block.HoldsList (3 + q + a) (pack W (answers 1)) x.mem := by
    simpa only [hLeftWords] using hRight
  have hFits := message_word_bounds hW hfit
  have hfTarget : Fits W i.val := i.isLt.trans hFits.db
  have hfBase : Fits W c.base := hFits.recScratch.of_le (by change 3 + q + 2 * a ≤ _; omega)
  have hfScratch : Fits W (c.base + c.width + 1) := hFits.recScratch
  have hfOne := Nat.one_lt_two_pow hW.ne'
  have hcLen : c.length = A := answer_length_eq_card _
  have hfLength : Fits W c.length := hcLen ▸ hFits.answer
  obtain ⟨s, heS, hmS, _, _, hwS, hiS, hQS, hAS⟩ := TwoMain.client_setup_code_exec x hn hN hi hfit
  rw [query_length_eq_card] at hQS
  rw [answer_length_eq_card] at hAS
  obtain ⟨v, heV, hmV, hwV, hiV, baseV, lenV, accV, leftV, rightV, _, _⟩ :=
    TwoMain.reconstruct_setup_code_exec s hW hQS hAS hFits.query hFits.answer hfBase
  change v.regs 17 = c.base at baseV
  have hMem : v.mem = x.mem := hmV.trans hmS
  have hLeftEnd : 3 + q + (pack W (answers 0)).length ≤ c.base := by
    rw [hLeftWords]; change 3 + q + a ≤ 3 + q + 2 * a; omega
  have hRightEnd : 3 + q + a + (pack W (answers 1)).length ≤ c.base := by
    rw [hRightWords]; change 3 + q + a + a ≤ 3 + q + 2 * a; omega
  have hStart : ReconstructInvariant W i answers 0 (tablePayload c.base v) := by
    refine ⟨leftV, rightV, ?_, (holds_list_table_payload_mem_iff hLeftEnd).2 (hMem.symm ▸ hLeft),
      (holds_list_table_payload_mem_iff hRightEnd).2 (hMem.symm ▸ hRight')⟩
    change v.regs 24 = (reconstructPrefix i answers 0).val
    rw [reconstruct_prefix_zero]
    exact accV
  obtain ⟨z, heZ, hFinal, oneZ⟩ := traverse_tables_code_exec c v
    (reconstruct_visit_spec i answers hW hfBase hfLength) (hiV.trans hiS) baseV (hwV.trans hwS)
    (lenV.trans hcLen.symm) hfScratch hfTarget hfLength hfOne hStart
  obtain ⟨_, _, hAccZ, _, _⟩ := hFinal
  have hAcc : z.regs 24 = (TwoBuild.clientReconstruct i answers).val := by
    change z.regs 24 = (reconstructPrefix i answers c.setCount).val at hAccZ
    have hFull : reconstructPrefix i answers c.setCount = TwoBuild.clientReconstruct i answers :=
      reconstruct_prefix_full i answers
    exact hAccZ.trans (congrArg ZMod.val hFull)
  have hfOut : Fits W 3 := hfBase.of_le (by change 3 ≤ 3 + q + 2 * a; omega)
  obtain ⟨y, outExec, outReg, hOutput⟩ := TwoMain.reconstruct_output_code_exec z hfOut oneZ
  obtain ⟨m, hm, hex⟩ := heS.seq (heV.seq (heZ.seq outExec.within))
  refine ⟨y, m, hex, outReg, hOutput.trans (congrArg (fun b => [b]) hAcc), ?_⟩
  let C := (TwoBuild.directScheme n).toPIRScheme.comm
  have hComm : C = 2 * (queryLength j + A) := by
    change (TwoBuild.directScheme n).toPIRScheme.comm = _
    rw [lagrange_comm_eq _ (TwoBuild.directScheme_isLagrange n), answer_length_eq_card]
  have hA : A ≤ C := by rw [hComm]; omega
  refine le_trans ?_ (client_message_steps_le (words := 0) hn hA (Nat.zero_le _) (stage_le_query_cap j))
  rw [hcLen] at hm
  change m ≤ 4 + clientSizesSteps n + (22 + (A * (18 + 25 * j + 26) + 7 + 4)) at hm
  rw [show 18 + 25 * j + 26 = 25 * j + 44 by omega] at hm
  have haBound : A * (25 * j + 44) ≤ A * (25 * j + 47) :=
    Nat.mul_le_mul_left A (by omega)
  omega

end DesignPIR.Lib.TwoClient
