import DesignPIR.Lib.RTwoTime.ClientFits
import DesignPIR.Lib.RTwoTime.ClientTraversal
import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.SummariesAlt.BoundedArrayCopy
import DesignPIR.Lib.TwoMain.ClientMessageLayout
import DesignPIR.Lib.TwoMain.ClientInputs
import CslibFrontier.Computability.WordRAM.InputArray

/-! The two fixed client programs with an address allowance polynomial in communication. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM TwoClient RamKit

private theorem copy_queries_bound {W L q m : ℕ} {x y : Data 48}
    (he : Exec W querySetupCode x y m) (hLeft : y.regs 25 = 3)
    (hRight : y.regs 26 = 3 + q) (hWords : y.regs 27 = q)
    (hfit : Fits W (3 + 2 * q)) (hL : 3 + 2 * q ≤ L) :
    ExecBoundedExact W L querySetupCode x y m := by
  cases he with
  | seq hCount he =>
    cases he with
    | seq hSetLeft he =>
      cases he with
      | seq hSetRight he =>
        cases he with
        | seq hSetBase he =>
          cases he with
          | @seq _ _ _ beforeCopy _ _ _ hSetLength hCopy =>
            let bank := beforeCopy.comap queryCopyBank
            have hSrc : bank.regs ArrayCopy.src = 3 :=
              (hCopy.regs_eq (i := 25) (by decide)).symm.trans hLeft
            have hDst : bank.regs ArrayCopy.dst = 3 + q :=
              (hCopy.regs_eq (i := 26) (by decide)).symm.trans hRight
            have hLen : bank.regs ArrayCopy.len = q :=
              (hCopy.regs_eq (i := 27) (by decide)).symm.trans hWords
            have hSrcFit : Fits W (bank.regs ArrayCopy.src + bank.regs ArrayCopy.len) := by
              rw [hSrc, hLen]
              exact hfit.of_le (by omega)
            have hDstFit : Fits W (bank.regs ArrayCopy.dst + bank.regs ArrayCopy.len) := by
              rw [hDst, hLen]
              exact hfit.of_le (by omega)
            obtain ⟨z, ⟨mz, _, hz⟩, _⟩ :=
              ArrayCopy.exec_of_separated_or_eq_bounded (W := W) (L := L) bank
                (hfit.of_le (by omega)) hSrcFit hDstFit
                (Or.inl (by rw [hSrc, hDst, hLen]))
                (by rw [hSrc, hLen]; omega) (by rw [hDst, hLen]; omega)
            have hRenamed := TreeMain.execBoundedExact_rename
              (show Function.Injective queryCopyBank by decide) hz
            obtain ⟨hState, hSteps⟩ := hRenamed.toExec.unique hCopy
            have hBounded := hState ▸ hSteps ▸ hRenamed
            exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hCount)
              (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hSetLeft)
                (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hSetRight)
                  (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hSetBase)
                    (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hSetLength) hBounded))))

private theorem query_setup_code_bounded {W L Q : ℕ} (x : Data 48)
    (hW : 0 < W) (hQ : x.regs 10 = Q) (hQfit : Fits W Q)
    (hbuf : Fits W (3 + 2 * packedWordCount W Q)) (hL : 3 + 2 * packedWordCount W Q ≤ L) :
    let q := packedWordCount W Q
    ∃ y, ExecBounded W L querySetupCode x y (7 * q + 16) ∧
      y.mem = ArrayCopy.copyPrefix x.mem 3 (3 + q) q ∧
      y.regs 2 = x.regs 2 ∧ y.regs 16 = x.regs 16 ∧
      y.regs 17 = 3 + 2 * q ∧ y.regs 21 = Q ∧
      y.regs 25 = 3 ∧ y.regs 26 = 3 + q ∧ y.regs 27 = q := by
  dsimp only
  obtain ⟨y, ⟨m, hTime, he⟩, hm, hw, hi, hb, hLen, hLeft, hRight, hWords⟩ :=
    TwoMain.query_setup_code_exec x hW hQ hQfit hbuf
  exact ⟨y, (copy_queries_bound he hLeft hRight hWords hbuf hL).within.mono hTime,
    hm, hw, hi, hb, hLen, hLeft, hRight, hWords⟩

private theorem const_state {W r m v : ℕ} {x y : Data r} {d : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.const d v)) x y m) :
    y = x.set d v := by
  cases h with
  | op he =>
    rw [Op.eval_const] at he
    exact (Data.put_eq_some.mp he).2.symm

private theorem store_bound {W L r m : ℕ} {x y : Data r} {addr src : Fin r}
    (h : Exec (B := Basis.standard) W (.op (.store addr src)) x y m)
    (ha : x.regs addr < L) :
    ExecBoundedExact (B := Basis.standard) W L (.op (.store addr src)) x y m := by
  cases h with
  | op he => exact .op ha he

private theorem query_output_bound {W L m : ℕ} {x y : Data 48}
    (he : Exec W queryOutputCode x y m) (hL : 2 < L) :
    ExecBoundedExact W L queryOutputCode x y m := by
  cases he with
  | seq hConst he =>
    cases he with
    | seq hAdd hStore =>
      have hAddr := (hAdd.regs_eq (i := 29) (by decide)).trans
        (show _ = 2 by rw [const_state hConst]; simp)
      exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hConst)
        (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hAdd) (store_bound hStore (hAddr.symm ▸ hL)))

private theorem reconstruct_output_bound {W L m : ℕ} {x y : Data 48}
    (he : Exec W reconstructOutputCode x y m) (hL : 3 < L) :
    ExecBoundedExact W L reconstructOutputCode x y m := by
  cases he with
  | seq hHeader he =>
    cases he with
    | seq hStoreLength he =>
      cases he with
      | seq hEntry hStoreEntry =>
        exact .seq (ExecBoundedExact.of_exec_regOnly (by decide) hHeader)
          (.seq (store_bound hStoreLength (by rw [const_state hHeader]; simpa using (by omega : 2 < L)))
            (.seq (ExecBoundedExact.of_exec_regOnly (by decide) hEntry)
              (store_bound hStoreEntry (by rw [const_state hEntry]; simpa using hL))))

private theorem pack_all_two {W : ℕ} {len : Fin 2 → ℕ} (xs : (b : Fin 2) → Bits (len b)) :
    packAll W xs = pack W (xs 0) ++ pack W (xs 1) := by
  change pack W (xs 0) ++ (pack W (xs 1) ++ []) = _
  rw [List.append_nil]

private theorem pack_all_two_length {W q : ℕ} {len : Fin 2 → ℕ}
    (xs : (b : Fin 2) → Bits (len b))
    (hleft : (pack W (xs 0)).length = q) (hright : (pack W (xs 1)).length = q) :
    (packAll W xs).length = 2 * q := by
  rw [pack_all_two, List.length_append, hleft, hright, two_mul]

private structure MessageWordBounds (W L n : ℕ) : Prop where
  db : Fits W n
  query : Fits W (Fintype.card (TwoBuild.QueryCoord (firstTreeStage n)))
  answer : Fits W (Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n)))
  queryScratch : Fits W (3 + 2 * queryWords W n + lagrangeWidth (firstTreeStage n) + 1)
  recScratch : Fits W (3 + queryWords W n + 2 * answerWords W n + lagrangeWidth (firstTreeStage n) + 1)
  queryBelow : 3 + 2 * queryWords W n + lagrangeWidth (firstTreeStage n) + 1 < L
  recBelow : 3 + queryWords W n + 2 * answerWords W n + lagrangeWidth (firstTreeStage n) + 1 < L

private theorem message_word_bounds {W L n : ℕ} (hW : 0 < W)
    (hfit : Fits W n) (hsize : Fits W (clientSizesAuxBound n)) (hL : clientSizesAuxBound n < L) :
    MessageWordBounds W L n := by
  let j := firstTreeStage n
  let w := lagrangeWidth j
  let Q := Fintype.card (TwoBuild.QueryCoord j)
  let A := Fintype.card (TwoBuild.AnswerCoord j)
  let k := 2 * (w + 1) * (Q + A)
  have hPayloadAux : k ≤ clientSizesAuxBound n := by
    rw [clientSizesAuxBound, query_length_eq_card, answer_length_eq_card]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hPayload := hsize.of_le hPayloadAux
  have hScale : Q + A ≤ 2 * (w + 1) * (Q + A) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (Q + A)
      (show 1 ≤ 2 * (w + 1) by omega)
  have hQ := hPayload.of_le ((Nat.le_add_right Q A).trans hScale)
  have hA := hPayload.of_le ((Nat.le_add_left A Q).trans hScale)
  obtain ⟨hqBuf, haBuf⟩ := TwoMain.client_workspaces_le j
  have hq : queryWords W n ≤ Q := RamKit.packed_word_count_le hW Q
  have ha : answerWords W n ≤ A := RamKit.packed_word_count_le hW A
  have hQuery : 3 + 2 * queryWords W n + w + 1 ≤ k :=
    (show 3 + 2 * queryWords W n + w + 1 ≤ 3 + 2 * Q + (w + 1) by omega).trans hqBuf
  have hReconstruct : 3 + queryWords W n + 2 * answerWords W n + w + 1 ≤ k :=
    (show 3 + queryWords W n + 2 * answerWords W n + w + 1 ≤
      3 + Q + 2 * A + (w + 1) by omega).trans haBuf
  refine ⟨hfit, hQ, hA, hPayload.of_le hQuery, hPayload.of_le hReconstruct, ?_, ?_⟩
  · exact (hQuery.trans hPayloadAux).trans_lt hL
  · exact (hReconstruct.trans hPayloadAux).trans_lt hL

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
private theorem client_query_code_bounded {n W L : ℕ} (hn : 2 ≤ n) (hW : 0 < W)
    (hfit : Fits W n) (hsize : Fits W (clientSizesAuxBound n)) (hL : clientSizesAuxBound n < L)
    (a : Fin n × Bits (TwoBuild.directScheme n).slen) :
    let P := TwoBuild.directScheme n
    let messages := packAll W (P.query a.1 a.2)
    ∃ y m, ExecBoundedExact W L queryCode (.init (queryInput P W a)) y m ∧
      y.regs 29 = 2 ∧ outputList y.mem 2 = messages ∧ 2 + messages.length < L ∧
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
  have hFits := message_word_bounds hW hfit hsize hL
  have hfTarget : Fits W i.val := i.isLt.trans hFits.db
  have hfBase : Fits W c.base := hFits.queryScratch.of_le (by change 3 + 2 * q ≤ _; omega)
  have hfScratch : Fits W (c.base + c.width + 1) := hFits.queryScratch
  have hfOne := Nat.one_lt_two_pow hW.ne'
  have hcLen : c.length = Q := query_length_eq_card _
  have hfLength : Fits W c.length := hcLen ▸ hFits.query
  have hBaseBelow : c.base + c.width + 1 < L := hFits.queryBelow
  have hCopyBelow : 3 + 2 * q ≤ L := by
    change 3 + 2 * q + lagrangeWidth j + 1 < L at hBaseBelow
    omega
  have hHeaderBelow : 2 < L := by omega
  obtain ⟨s, heS, hmS, _, _, hwS, hiS, hQS, _⟩ :=
    client_setup_code_bounded x hn hN hi hfit hsize hHeaderBelow
  rw [query_length_eq_card] at hQS
  obtain ⟨v, heV, hmV, hwV, hiV, baseV, lenV, _, rightV, wordsV⟩ :=
    query_setup_code_bounded s hW hQS hFits.query hfBase hCopyBelow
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
  have hBaseAddress : (queryContext W i).base ≤ L := by
    change c.base ≤ L
    omega
  obtain ⟨z, heZ, hFinal, _⟩ := traverse_tables_code_bounded (L := L) c v
    (query_visit_bounded_spec i seed hW hfBase hfLength hBaseAddress) (hiV.trans hiS) baseV (hwV.trans hwS)
    (lenV.trans hcLen.symm) hfScratch hBaseBelow hfTarget hfLength hfOne hStart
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
  have hRun := heS.seq (heV.seq (heZ.seq (query_output_bound outExec hHeaderBelow).within))
  obtain ⟨m, hm, hex⟩ := hRun
  refine ⟨y, m, hex, outReg, hOutput, ?_, ?_⟩
  · rw [hWordsLen]
    omega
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
private theorem client_reconstruct_code_bounded {n W L : ℕ} (hn : 2 ≤ n) (hW : 0 < W)
    (hfit : Fits W n) (hsize : Fits W (clientSizesAuxBound n)) (hL : clientSizesAuxBound n < L)
    (a : Fin n × Bits (TwoBuild.directScheme n).slen ×
      ((b : Fin 2) → Bits ((TwoBuild.directScheme n).alen b))) :
    let P := TwoBuild.directScheme n
    ∃ y m, ExecBoundedExact W L reconstructCode (.init (reconstructInput P W a)) y m ∧
      y.regs 29 = 2 ∧ outputList y.mem 2 = [(P.reconstruct a.1 a.2.1 a.2.2).val] ∧
      3 < L ∧ m + 1 ≤ clientBudget (firstTreeStage n) P.toPIRScheme.comm := by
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
  have hFits := message_word_bounds hW hfit hsize hL
  have hfTarget : Fits W i.val := i.isLt.trans hFits.db
  have hfBase : Fits W c.base := hFits.recScratch.of_le (by change 3 + q + 2 * a ≤ _; omega)
  have hfScratch : Fits W (c.base + c.width + 1) := hFits.recScratch
  have hfOne := Nat.one_lt_two_pow hW.ne'
  have hcLen : c.length = A := answer_length_eq_card _
  have hfLength : Fits W c.length := hcLen ▸ hFits.answer
  have hBaseBelow : c.base + c.width + 1 < L := hFits.recBelow
  have hHeaderBelow : 3 < L := by
    change 3 + q + 2 * a + lagrangeWidth j + 1 < L at hBaseBelow
    omega
  obtain ⟨s, heS, hmS, _, _, hwS, hiS, hQS, hAS⟩ :=
    client_setup_code_bounded (L := L) x hn hN hi hfit hsize (by omega)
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
  have hBaseAddress : (reconstructContext W i).base ≤ L := by
    change c.base ≤ L
    omega
  obtain ⟨z, heZ, hFinal, oneZ⟩ := traverse_tables_code_bounded (L := L) c v
    (reconstruct_visit_bounded_spec i answers hW hfBase hfLength hBaseAddress) (hiV.trans hiS) baseV (hwV.trans hwS)
    (lenV.trans hcLen.symm) hfScratch hBaseBelow hfTarget hfLength hfOne hStart
  obtain ⟨_, _, hAccZ, _, _⟩ := hFinal
  have hAcc : z.regs 24 = (TwoBuild.clientReconstruct i answers).val := by
    change z.regs 24 = (reconstructPrefix i answers c.setCount).val at hAccZ
    have hFull : reconstructPrefix i answers c.setCount = TwoBuild.clientReconstruct i answers :=
      reconstruct_prefix_full i answers
    exact hAccZ.trans (congrArg ZMod.val hFull)
  have hfOut : Fits W 3 := hfBase.of_le (by change 3 ≤ 3 + q + 2 * a; omega)
  obtain ⟨y, outExec, outReg, hOutput⟩ := TwoMain.reconstruct_output_code_exec z hfOut oneZ
  have heVBound := ExecBounded.of_execWithin_regOnly (L := L) (by decide) heV
  obtain ⟨m, hm, hex⟩ := heS.seq (heVBound.seq (heZ.seq
    (reconstruct_output_bound outExec hHeaderBelow).within))
  refine ⟨y, m, hex, outReg, hOutput.trans (congrArg (fun b => [b]) hAcc), hHeaderBelow, ?_⟩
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

private theorem direct_query_input_fits {n W L : ℕ} (hW : 0 < W)
    (hfit : Fits W n) (hsize : Fits W (clientSizesAuxBound n)) (hL : clientSizesAuxBound n < L)
    (a : Fin n × Bits (TwoBuild.directScheme n).slen) :
    InputFits W (queryInput (TwoBuild.directScheme n) W a) := by
  have hBounds := message_word_bounds hW hfit hsize hL
  refine TwoMain.inputFits_header hfit (hfit.of_le a.1.isLt.le)
    (fun _ hv => pack_fits a.2 hv) ?_
  have hlen : (pack W a.2).length = queryWords W n := length_pack_query (n := n) hW a.2
  rw [hlen]
  exact hBounds.queryScratch.of_le (by omega)

private theorem reconstruct_fits {n W Q A : ℕ} {P : PreprocessedPIRScheme n 2}
    (hW : 0 < W) (hn : Fits W n) (hQ : P.slen = Q) (hA : ∀ b, P.alen b = A)
    (hfit : Fits W (Q + 2 * A + 2)) (a : Fin n × Bits P.slen × ((b : Fin 2) → Bits (P.alen b))) :
    InputFits W (reconstructInput P W a) := by
  have hQA : Fits W (P.slen + P.alen 0 + P.alen 1 + 2) := by
    rw [hQ, hA 0, hA 1, Nat.add_assoc Q, ← two_mul]
    exact hfit
  unfold reconstructInput
  rw [List.append_assoc]
  refine TwoMain.inputFits_header hn (hn.of_le a.1.isLt.le) ?_ (hQA.of_le ?_)
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact RamKit.pack_fits a.2.1 hv
    · exact RamKit.pack_all_fits a.2.2 hv
  · have hpack : packAll W a.2.2 = pack W (a.2.2 0) ++ pack W (a.2.2 1) := by
      simp [packAll, List.finRange_succ]
    rw [hpack, List.length_append, List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add (RamKit.length_pack_le hW a.2.1)
      (Nat.add_le_add (RamKit.length_pack_le hW (a.2.2 0))
        (RamKit.length_pack_le hW (a.2.2 1)))) _ |>.trans_eq
        (by simp only [Nat.add_assoc])

private theorem direct_reconstruct_input_fits {n W : ℕ} (hW : 0 < W)
    (hfit : Fits W n) (hsize : Fits W (clientSizesAuxBound n))
    (a : Fin n × Bits (TwoBuild.directScheme n).slen ×
      ((b : Fin 2) → Bits ((TwoBuild.directScheme n).alen b))) :
    InputFits W (reconstructInput (TwoBuild.directScheme n) W a) := by
  let Q := Fintype.card (TwoBuild.QueryCoord (firstTreeStage n))
  let A := Fintype.card (TwoBuild.AnswerCoord (firstTreeStage n))
  have hQA : Q + 2 * A + 2 ≤ clientSizesAuxBound n := by
    obtain ⟨_, hbuf⟩ := TwoMain.client_workspaces_le (firstTreeStage n)
    have hmul : 2 * (lagrangeWidth (firstTreeStage n) + 1) * (Q + A) ≤
        clientSizesAuxBound n := by
      rw [clientSizesAuxBound, query_length_eq_card, answer_length_eq_card]
      exact (le_max_right _ _).trans (le_max_right _ _)
    change 3 + Q + 2 * A + (lagrangeWidth (firstTreeStage n) + 1) ≤
      2 * (lagrangeWidth (firstTreeStage n) + 1) * (Q + A) at hbuf
    omega
  exact reconstruct_fits (P := TwoBuild.directScheme n) (Q := Q) (A := A)
    hW hfit rfl (fun _ => rfl) (hsize.of_le hQA) a

private theorem client_address_bound_eq (C : ℕ) :
    clientAddressBound C 3 2 = 3 * (C + 1) ^ 2 := by
  have hcast : (3 : ℝ) * ((C : ℝ) + 1) ^ 2 = ((3 * (C + 1) ^ 2 : ℕ) : ℝ) := by
    norm_cast
  unfold clientAddressBound
  rw [hcast, Nat.floor_natCast]

private theorem direct_client_bounds (n : ℕ) (hn : 2 ≤ n) :
    let P := TwoBuild.directScheme n
    let C := P.toPIRScheme.comm
    let B := clientAddressBound C 3 2
    let T := clientBudget (firstTreeStage n) C
    RunsWithinAddressBound queryProgram n B (queryInput P)
      (fun W a => packAll W (P.query a.1 a.2)) T ∧
    RunsWithinAddressBound reconstructProgram n B (reconstructInput P)
      (fun _ a => [(P.reconstruct a.1 a.2.1 a.2.2).val]) T := by
  intro P C B T
  have hsize : clientSizesAuxBound n < B := by
    have h := clientSizesAuxBound_le_comm n
    change clientSizesAuxBound n ≤ 2 * (C + 1) ^ 2 at h
    change clientSizesAuxBound n < clientAddressBound C 3 2
    rw [client_address_bound_eq]
    have hpos : 0 < (C + 1) ^ 2 := by positivity
    omega
  have hfits (W : ℕ) (hadmit : n + B ≤ 2 ^ W) :
      0 < W ∧ Fits W n ∧ Fits W (clientSizesAuxBound n) := by
    have hW : 0 < W := by
      by_contra! hw
      have he : W = 0 := by omega
      rw [he, pow_zero] at hadmit
      omega
    exact ⟨hW, RAddr.fits_of_address_admission hadmit (by omega),
      RAddr.fits_of_address_admission hadmit (by omega)⟩
  have hQuery : RunsWithinAddressBound queryProgram n B (queryInput P)
      (fun W a => packAll W (P.query a.1 a.2)) T := by
    refine RAddr.runsWithinAddressBound_of_execBounded (c := queryCode) (n := n)
      (B := B) (T := T) (enc := queryInput P) (f := fun W a => packAll W (P.query a.1 a.2))
      29 ?_ ?_
    · intro W hW a
      obtain ⟨hW, hnFit, hSizeFit⟩ := hfits W hW
      exact direct_query_input_fits (n := n) hW hnFit hSizeFit hsize a
    · intro W hW a
      obtain ⟨hW, hnFit, hSizeFit⟩ := hfits W hW
      obtain ⟨y, m, he, hreg, hOut, hbound, htime⟩ :=
        client_query_code_bounded (n := n) hn hW hnFit hSizeFit hsize a
      exact ⟨y, m, he, htime, hreg.symm ▸ hOut, hreg.symm ▸ hbound⟩
  have hReconstruct : RunsWithinAddressBound reconstructProgram n B (reconstructInput P)
      (fun _ a => [(P.reconstruct a.1 a.2.1 a.2.2).val]) T := by
    refine RAddr.runsWithinAddressBound_of_execBounded (c := reconstructCode) (n := n)
      (B := B) (T := T) (enc := reconstructInput P)
      (f := fun _ a => [(P.reconstruct a.1 a.2.1 a.2.2).val]) 29 ?_ ?_
    · intro W hW a
      obtain ⟨hW, hnFit, hSizeFit⟩ := hfits W hW
      exact direct_reconstruct_input_fits (n := n) hW hnFit hSizeFit a
    · intro W hW a
      obtain ⟨hW, hnFit, hSizeFit⟩ := hfits W hW
      obtain ⟨y, m, he, hreg, hOut, hbound, htime⟩ :=
        client_reconstruct_code_bounded (n := n) hn hW hnFit hSizeFit hsize a
      exact ⟨y, m, he, htime, hreg.symm ▸ hOut, by simpa only [hreg, List.length_singleton] using hbound⟩
  exact ⟨hQuery, hReconstruct⟩

private theorem client_bounds_of_storage (n : ℕ) (hn : 2 ≤ n) (s : TwoBuild.Storage n) :
    let P := RTimingFacts.commonTwoStorageScheme s
    let B := clientAddressBound P.toPIRScheme.comm 3 2
    let T := clientBudget (firstTreeStage n) P.toPIRScheme.comm
    ClientQueryWithinAddressBound queryProgram P B T ∧
      ClientReconstructWithinAddressBound reconstructProgram P B T := by
  have hDirect := direct_client_bounds n hn
  dsimp only [ClientQueryWithinAddressBound, ClientReconstructWithinAddressBound,
    RTimingFacts.commonTwoStorageScheme, CommonPreprocessedPIRScheme.toPreprocessedPIRScheme,
    CommonPreprocessedPIRScheme.toPIRScheme, PreprocessedPIRScheme.toPIRScheme, Scheme.comm,
    queryInput, reconstructInput, TwoBuild.directScheme] at hDirect ⊢
  exact hDirect

/-- The fixed client programs work at every word length admitted by the same quadratic
communication bound, for the dense and padded forms of the common two-server scheme. -/
theorem twoClientBounds : ∃ KclientAddr : ℝ, ∃ degree : ℕ,
    ∀ (jStar : ℕ) (hjStar : 1 ≤ jStar) n, 2 ≤ n →
      let P := RTimingFacts.commonTwoScheme n jStar hjStar
      let B := clientAddressBound P.toPIRScheme.comm KclientAddr degree
      let T := clientBudget (firstTreeStage n) P.toPIRScheme.comm
      ClientQueryWithinAddressBound queryProgram P B T ∧
        ClientReconstructWithinAddressBound reconstructProgram P B T := by
  refine ⟨3, 2, fun jStar hjStar n hn => ?_⟩
  unfold RTimingFacts.commonTwoScheme
  exact client_bounds_of_storage n hn _

end DesignPIR.Lib.RTwoTime
