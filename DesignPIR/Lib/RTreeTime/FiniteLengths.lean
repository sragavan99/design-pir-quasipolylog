import DesignPIR.Lib.RTreeTime.FiniteGuard
import DesignPIR.Lib.RTreeTime.Lengths
import DesignPIR.Lib.RTreeTime.TimedFamily

/-! Finite fallback rows for the uniform lengths program of the timed tree. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts RTwoTime RamKit Finset Filter

private theorem common_scheme_lengths_length {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) :
    (commonSchemeLengths P).length = 2 + 2 * s := by
  simp [commonSchemeLengths, clientLengths]
  omega

private noncomputable def smallLengthWordBound (small : SmallTreeConstructor) {t : ℕ}
    (ht : 2 ≤ t) (N : ℕ) : ℕ := by
  classical
  exact (Finset.univ : Finset (Fin N)).sup fun i =>
    if hn : 2 ≤ i.val then
      Finset.univ.sup fun G : {G : TimingSmallTreeDesigns i.val t // G.Admissible} =>
        (commonSchemeLengths (small.scheme hn ht G.1 G.2)).toFinset.sup id
    else 0

private theorem small_length_word_le (small : SmallTreeConstructor) {n t N : ℕ}
    (ht : 2 ≤ t) (hn : 2 ≤ n) (hN : n < N) (G : TimingSmallTreeDesigns n t)
    (hG : G.Admissible) {v : ℕ} (hv : v ∈ commonSchemeLengths (small.scheme hn ht G hG)) :
    v ≤ smallLengthWordBound small ht N := by
  classical
  unfold smallLengthWordBound
  refine le_trans ?_ (Finset.le_sup (b := (⟨n, hN⟩ : Fin N)) (Finset.mem_univ _))
  simp only [Fin.val_mk, dite_eq_left hn]
  refine le_trans ?_ (Finset.le_sup
    (b := (⟨G, hG⟩ : {G : TimingSmallTreeDesigns n t // G.Admissible})) (Finset.mem_univ _))
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr hv)

private def IsFallbackLength (t : ℕ) (ε : ℝ) (jStar n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ depirTreeRange t ε (firstTreeStage n) jStar

private noncomputable def treeFallbackLengthRows (small : SmallTreeConstructor) {t : ℕ}
    (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) (fallback : TimingFallbackFamily t)
    (hFallback : fallback.Admissible ε) (N : ℕ) : List (List ℕ × List ℕ) := by
  classical
  let jStar := leastStage t ε hε
  exact (List.ofFn fun i : Fin N => if h : IsFallbackLength t ε jStar i.val then
    some ([i.val], commonSchemeLengths (timedTreeFamily small ht hε fallback hFallback h.1).1)
    else none).filterMap id

private theorem mem_tree_fallback_length_rows (small : SmallTreeConstructor) {t : ℕ}
    (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) (fallback : TimingFallbackFamily t)
    (hFallback : fallback.Admissible ε) (N : ℕ) (row : List ℕ × List ℕ) :
    row ∈ treeFallbackLengthRows small ht hε fallback hFallback N ↔
      ∃ (n : ℕ) (hn : 2 ≤ n), n < N ∧
        ¬ depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε) ∧
        row.1 = [n] ∧ row.2 = commonSchemeLengths (timedTreeFamily small ht hε fallback hFallback hn).1 := by
  classical
  rw [treeFallbackLengthRows, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    by_cases h : IsFallbackLength t ε (leastStage t ε hε) i.val
    · simp only [id_eq, dite_eq_left h, Option.some.injEq] at he
      exact ⟨i.val, h.1, i.isLt, h.2, congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩
    · simp [h] at he
  · rintro ⟨n, hn, hN, hb, hKey, hValue⟩
    let i : Fin N := ⟨n, hN⟩
    have h : IsFallbackLength t ε (leastStage t ε hε) i.val := ⟨hn, hb⟩
    refine ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, ?_⟩
    simp only [id_eq, dite_eq_left h, Option.some.injEq]
    exact Prod.ext hKey.symm hValue.symm

private theorem find_tree_fallback_length_row (small : SmallTreeConstructor) {t n : ℕ}
    (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) (fallback : TimingFallbackFamily t)
    (hFallback : fallback.Admissible ε) {N : ℕ} (hn : 2 ≤ n) (hN : n < N)
    (hbad : ¬ depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε)) :
    let rows := treeFallbackLengthRows small ht hε fallback hFallback N
    let output := commonSchemeLengths (timedTreeFamily small ht hε fallback hFallback hn).1
    rows.find? (fun row => row.1 == [n]) = some ([n], output) := by
  dsimp only
  let rows := treeFallbackLengthRows small ht hε fallback hFallback N
  let output := commonSchemeLengths (timedTreeFamily small ht hε fallback hFallback hn).1
  have hrow : ([n], output) ∈ rows :=
    (mem_tree_fallback_length_rows small ht hε fallback hFallback N _).mpr
      ⟨n, hn, hN, hbad, rfl, rfl⟩
  change rows.find? (fun row => row.1 == [n]) = some ([n], output)
  cases h : rows.find? (fun row => row.1 == [n]) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp h) _ hrow (by simp))
  | some row =>
    have hkey : row.1 = [n] :=
      beq_iff_eq.mp (List.find?_some (p := fun row : List ℕ × List ℕ => row.1 == [n]) h)
    obtain ⟨k, hk, _, _, hkKey, hkVal⟩ :=
      (mem_tree_fallback_length_rows small ht hε fallback hFallback N _).mp
        (List.mem_of_find?_eq_some h)
    have hnk : n = k := by simpa using hkey.symm.trans hkKey
    subst k
    congr 1
    exact Prod.ext hkey hkVal

private theorem finite_rows_steps_le {rows : List (List ℕ × List ℕ)} {cost : ℕ}
    (h : ∀ row ∈ rows, 5 * (row.1.length + 1) + (3 * (row.2.length + 1) + 1) ≤ cost) :
    finiteRowsSteps rows ≤ cost * rows.length := by
  induction rows with
  | nil => simp [finiteRowsSteps]
  | cons row rows ih =>
    obtain ⟨key, value⟩ := row
    simp only [finiteRowsSteps, List.length_cons, Nat.mul_succ]
    have hhere := h (key, value) (by simp)
    have htail := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    exact Nat.add_le_add hhere htail |>.trans_eq (Nat.add_comm cost _)

private def fallbackLengthsRowsCode (rows : List (List ℕ × List ℕ)) : Code Basis.standard 22 :=
  finiteRowsCode 20 21 0 (.op (.copy 0 0)) rows

private def activeLengthsBank : Fin 20 → Fin 22 :=
  Fin.castAdd 2

private theorem active_lengths_comap_init {n : ℕ} {z : Data 22}
    (hFrame : LookupFrame 20 21 (.init [n]) z) :
    z.comap activeLengthsBank = .init [n] := by
  apply Data.ext
  · funext i
    have hij (j : Fin 22) (hj : 20 ≤ j.val) : activeLengthsBank i ≠ j := by
      intro he
      have hv := congrArg Fin.val he
      have hi := i.isLt
      change i.val = j.val at hv
      omega
    exact hFrame.2 _ (hij 20 (by decide)) (hij 21 (by decide))
  · exact hFrame.1

private theorem fallback_rows_bounded {W B : ℕ} (rows : List (List ℕ × List ℕ)) {n : ℕ}
    {output : List ℕ} {z : Data 22} (hInit : outputList z.mem 0 = [n])
    (hFind : rows.find? (fun row => row.1 == [n]) = some ([n], output))
    (hW : B ≤ 2 ^ W) (hRows : ∀ row ∈ rows, row.1.length < B ∧ row.2.length < B ∧
      (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v)) :
    ∃ y, ExecBounded W B (fallbackLengthsRowsCode rows) z y (finiteRowsSteps rows) ∧
      outputList y.mem (y.regs 0) = output ∧ y.regs 0 + output.length < B := by
  obtain ⟨y, hy, hPost⟩ := finiteRowsCode_exec (addr := 20) (word := 21) (out := 0) (T := 0)
    (fallback := .op (.copy 0 0)) (Q := fun _ => False) (by decide) hW rows hInit
    (fun h => by rw [hFind] at h; cases h) hRows
  simp only [hFind, Option.map_some] at hPost
  exact ⟨y, by simpa only [Nat.add_zero, fallbackLengthsRowsCode] using hy,
    by simpa only [hPost.1, Nat.zero_add] using hPost.2⟩

private theorem stored_address_cast (n dlen K : ℕ) :
    storedAddressBound n dlen (K : ℝ) = K * (n + dlen) := by
  rw [storedAddressBound, ← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]

set_option maxHeartbeats 1800000 in
open Classical in
/-- The timed tree has one lengths program for all database sizes. Its code uses the
chosen fallback family only for the finitely many invalid active-branch sizes. -/
theorem timed_tree_lengths_for (hcounts : Statements.lem_depir_counts) (small : SmallTreeConstructor) :
    ∃ Klengths : ℝ, ∀ {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε),
      ∃ Kaddr KsmallLengths : ℝ, ∀ (fallback : TimingFallbackFamily t)
        (hFallback : fallback.Admissible ε),
        ∃ (rL : ℕ) (pL : Program Basis.standard rL), ∀ n (hn : 2 ≤ n),
          let P := (timedTreeFamily small ht hε fallback hFallback hn).1
          let jStar := leastStage t ε hε
          let J := firstTreeStage n
          LengthsWithinAddressBound pL P (storedAddressBound n P.dlen Kaddr)
            ⌊(if depirTreeRange t ε J jStar then
              Klengths * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm
            else KsmallLengths)⌋₊ := by
  classical
  refine ⟨209, ?_⟩
  intro t ht ε hε
  let jStar := leastStage t ε hε
  have hStar : 1 ≤ jStar := leastStage_pos t ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_tree_range ht hε)
  obtain ⟨Kactive, hActive⟩ := tree_lengths_exec_for hcounts ht hStar
  let F := smallLengthWordBound small ht N
  let len := 2 + 2 * (t + 1)
  let Kaddr := max Kactive (2 ^ N + F + N + len + 2)
  let rowCost := 5 * (1 + 1) + (3 * (len + 1) + 1)
  let smallTime := rowCost * N
  refine ⟨(Kaddr : ℝ), ((smallTime + 9 : ℕ) : ℝ), ?_⟩
  intro fallback hFallback
  let rows := treeFallbackLengthRows small ht hε fallback hFallback N
  let mask := finiteSizeMask N (IsFallbackLength t ε jStar)
  let active := (commonTreeLengthsCode t jStar).rename activeLengthsBank
  let code := finiteGuardCode 20 21 mask (fallbackLengthsRowsCode rows) active
  refine ⟨22, code.program 0, ?_⟩
  intro n hn
  let P := (timedTreeFamily small ht hε fallback hFallback hn).1
  let J := firstTreeStage n
  let B := storedAddressBound n P.dlen (Kaddr : ℝ)
  let dim := t * (2 ^ jStar * J ^ 2) * P.toPIRScheme.comm
  let bodyTime := if depirTreeRange t ε J jStar then 200 * dim else smallTime
  let T := ⌊(if depirTreeRange t ε J jStar then
    (209 : ℝ) * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm
    else ((smallTime + 9 : ℕ) : ℝ))⌋₊
  change LengthsWithinAddressBound (code.program 0) P B T
  have hB : B = Kaddr * (n + P.dlen) := stored_address_cast ..
  have hKaddr : Kaddr ≤ B := by rw [hB]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hBase : 2 ^ N + F + N + len + 2 ≤ B := (le_max_right _ _).trans hKaddr
  have hwN : N < B := by have := Nat.zero_le (2 ^ N); omega
  have hwF : F < B := by have := Nat.zero_le (2 ^ N); omega
  have hLen : len < B := by have := Nat.zero_le (2 ^ N); omega
  have hB1 : 1 < B := by have := Nat.zero_le (2 ^ N); omega
  have hRowsLen : rows.length ≤ N := by
    dsimp only [rows, treeFallbackLengthRows]
    exact (List.length_filterMap_le _ _).trans_eq List.length_ofFn
  have hSmallTime : finiteRowsSteps rows ≤ smallTime := by
    have hEach : ∀ row ∈ rows,
        5 * (row.1.length + 1) + (3 * (row.2.length + 1) + 1) ≤ rowCost := by
      intro row hr
      obtain ⟨k, hk, _, _, hkey, hval⟩ :=
        (mem_tree_fallback_length_rows small ht hε fallback hFallback N row).mp hr
      rw [hkey, hval, common_scheme_lengths_length]
      rfl
    exact (finite_rows_steps_le hEach).trans (Nat.mul_le_mul_left _ hRowsLen)
  have hBit : wordBit mask ((.init [n] : Data 22).mem 1) = 1 ↔
      ¬ depirTreeRange t ε J jStar := by
    change wordBit (finiteSizeMask N (IsFallbackLength t ε jStar)) n = 1 ↔ _
    rw [word_bit_finite_size_mask]
    refine ⟨fun h => h.2.2, fun h => ⟨?_, hn, h⟩⟩
    by_contra! hbig
    exact h (hN n hbig).2
  have hTime : bodyTime + 8 + 1 ≤ T := by
    by_cases hR : depirTreeRange t ε J jStar
    · have hP : P = TREE n t jStar hn ht hStar hR.1 :=
        congrArg Prod.fst (timedTreeFamily_large small ht hε fallback hFallback hn hR)
      have hStage : Nat.clog 2 (t + 1) * jStar < J := hR.1
      have hJpos : 1 ≤ J := by omega
      have hComm : 1 ≤ P.toPIRScheme.comm := by
        rw [hP, TREE_toPIRScheme]
        exact (TreeServers.output_count_pos J jStar 0).trans
          (TreeServers.level_lengths_le_comm (treeConfiguration hStar) hn ht hR.1
            (level := 0) (Nat.zero_le _)).2
      have hDim : 1 ≤ dim :=
        Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos Nat.one_le_two_pow (Nat.pow_pos hJpos))) hComm
      have hBudget : 200 * dim + 8 + 1 ≤ 209 * dim := by omega
      change (if depirTreeRange t ε J jStar then 200 * dim else smallTime) + 8 + 1 ≤ _
      rw [ite_eq_left hR]
      apply hBudget.trans
      apply Nat.le_floor
      change ((209 * dim : ℕ) : ℝ) ≤
        (if depirTreeRange t ε J jStar then
          (209 : ℝ) * t * (2 : ℝ) ^ jStar * (J : ℝ) ^ 2 * P.toPIRScheme.comm
        else ((smallTime + 9 : ℕ) : ℝ))
      rw [ite_eq_left hR]
      apply le_of_eq
      dsimp only [dim]
      push_cast
      ring
    · simp only [bodyTime, T, ite_eq_right hR, Nat.floor_natCast, Nat.add_assoc, Nat.reduceAdd, le_refl]
  unfold LengthsWithinAddressBound
  apply RAddr.runsWithinAddressBound_of_execBounded 0
  · intro W hW _
    have hf := RAddr.fits_of_address_admission (n := n) (B := B) hW (v := n) (by omega)
    exact ⟨hf.of_le (by simpa using (show 1 ≤ n by omega)), by simpa using hf⟩
  · intro W hW _
    let Q (y : Data 22) : Prop :=
      outputList y.mem (y.regs 0) = commonSchemeLengths P ∧
        y.regs 0 + (commonSchemeLengths P).length < B
    have hWord : B ≤ 2 ^ W := by omega
    have hFit (v : ℕ) (hv : v < B) : Fits W v := hv.trans_le hWord
    have hMask : Fits W mask := by
      apply hFit
      refine (finite_size_mask_lt _ _).trans_le ?_
      have := Nat.zero_le (2 ^ N)
      omega
    have hWpos : 0 < W := by
      by_contra! h
      have : W = 0 := by omega
      simp [this] at hW
      omega
    have hRun : ∀ z, LookupFrame (20 : Fin 22) 21 (.init [n]) z →
        ∃ y, ExecBounded W B
          (if wordBit mask ((.init [n] : Data 22).mem 1) = 1 then
            fallbackLengthsRowsCode rows else active) z y bodyTime ∧ Q y := by
      intro z hz
      by_cases hR : depirTreeRange t ε J jStar
      · rw [ite_eq_right (fun h => hBit.mp h hR)]
        have hStage : Nat.clog 2 (t + 1) * jStar < firstTreeStage n := hR.1
        let A := TREE n t jStar hn ht hStar hStage
        have hP : P = A :=
          congrArg Prod.fst (timedTreeFamily_large small ht hε fallback hFallback hn hR)
        have hBA : Kactive * (n + A.dlen) ≤ B := by
          rw [← hP, hB]
          exact Nat.mul_le_mul_right _ (le_max_left _ _)
        have hWA : n + Kactive * (n + A.dlen) ≤ 2 ^ W :=
          (Nat.add_le_add_left hBA _).trans hW
        obtain ⟨y, m, he, hm, hout, hEnd⟩ := hActive hn hStage W hWA
        rw [← active_lengths_comap_init hz] at he
        have hBank : activeLengthsBank.Injective := Fin.castAdd_injective 20 2
        let y' := y.extend activeLengthsBank z
        have he' := (TreeMain.execBoundedExact_rename hBank he).mono_bound hBA
        have hyPtr : y'.regs 0 = y.regs 0 := by
          change y'.regs (activeLengthsBank 0) = _
          exact hBank.extend_apply ..
        have hm' : m + 1 ≤ 200 * dim := by
          dsimp only [dim]
          rw [hP]
          exact hm
        refine ⟨y', he'.within.mono ?_, ?_⟩
        · simp only [bodyTime, ite_eq_left hR]
          exact (Nat.le_succ m).trans hm'
        · change outputList y.mem (y'.regs 0) = commonSchemeLengths P ∧
            y'.regs 0 + (commonSchemeLengths P).length < B
          rw [hyPtr, hP]
          exact ⟨hout, hEnd.trans_le hBA⟩
      · rw [ite_eq_left (hBit.mpr hR)]
        have hsmall : n < N := by by_contra! h; exact hR (hN n h).2
        have hFind := find_tree_fallback_length_row small ht hε fallback hFallback hn hsmall hR
        have hInit : outputList z.mem 0 = [n] := by rw [hz.1]; exact outputList_init _
        have hRows : ∀ row ∈ rows, row.1.length < B ∧ row.2.length < B ∧
            (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v) := by
          intro row hr
          obtain ⟨k, hk, hNk, hb, hkey, hval⟩ :=
            (mem_tree_fallback_length_rows small ht hε fallback hFallback N row).mp hr
          refine ⟨by rw [hkey]; simp; omega,
            by rw [hval, common_scheme_lengths_length]; exact hLen, ?_, ?_⟩
          · intro v hv
            rw [hkey, List.mem_singleton] at hv
            exact hFit v (hv ▸ hNk.trans hwN)
          · intro v hv
            rw [hval, timedTreeFamily_small small ht hε fallback hFallback hk hb] at hv
            exact hFit v ((small_length_word_le small ht hk hNk _ _ hv).trans_lt hwF)
        obtain ⟨y, hy, hPost⟩ := fallback_rows_bounded rows hInit hFind hWord hRows
        exact ⟨y, hy.mono (by simpa only [bodyTime, ite_eq_right hR] using hSmallTime), hPost⟩
    obtain ⟨y, ⟨m, hm, he⟩, hout, hEnd⟩ :=
      finiteGuardCode_exec (addr := (20 : Fin 22)) (word := 21) (by decide) hWpos hB1 hMask Q hRun
    exact ⟨y, m, he, (Nat.add_le_add_right hm 1).trans hTime, hout, hEnd⟩

end DesignPIR.Lib.RTreeTime
