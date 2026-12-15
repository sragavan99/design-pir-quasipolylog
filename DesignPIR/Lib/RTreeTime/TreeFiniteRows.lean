import DesignPIR.Lib.RTreeTime.FiniteTaskRows
import DesignPIR.Lib.RTreeTime.TimedFamily

/-! The finite preprocessing and direct evaluations of the prescribed tree family. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RTimingFacts RTwoTime RamKit

/-- At any fixed size, preprocessing takes only a database. -/
noncomputable def finiteTreePrepRole {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) :
    FiniteRoleAt n where
  Input := Bits n
  inputFinite := inferInstance
  enc := fun W db => n :: pack W db
  out := fun W db => pack W (P.prep db)
  width := max n P.dlen
  head := fun _ _ => rfl
  injective := by
    intro W hW x y h
    exact pack_injective hW (List.cons.inj h).2
  encodeStable := by
    intro W V hW hV hWB hVB db
    rw [pack_eq_of_length_le hW hV ((le_max_left ..).trans hWB) ((le_max_left ..).trans hVB)]
  outputStable := fun _ _ hW hV hWB hVB db =>
    pack_eq_of_length_le hW hV ((le_max_right ..).trans hWB) ((le_max_right ..).trans hVB) _

/-- At any fixed size, the direct answer also takes a leaf number and its packed query. -/
noncomputable def finiteTreeDirectRole {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) :
    FiniteRoleAt n where
  Input := Σ b : Fin s, Bits n × Bits (P.qlen b)
  inputFinite := inferInstance
  enc := fun W a => serverDBInput P.toPreprocessedPIRScheme a.1 W a.2
  out := fun W a => pack W (P.answer a.1 (P.prep a.2.1) a.2.2)
  width := max n (Finset.univ.sup fun b : Fin s => max (P.qlen b) (P.alen b))
  head := fun _ _ => rfl
  injective := by
    intro W hW
    rintro ⟨b, db, q⟩ ⟨b', db', q'⟩ h
    simp only [serverDBInput, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    have hb : b = b' := Fin.ext h.1
    subst b'
    have hqLen : (pack W q).length = (pack W q').length := by rw [length_pack hW, length_pack hW]
    obtain ⟨hq, hdb⟩ := List.append_inj h.2 hqLen
    obtain rfl := pack_injective hW hq
    obtain rfl := pack_injective hW hdb
    rfl
  encodeStable := by
    intro W V hW hV hWB hVB a
    rcases a with ⟨b, db, q⟩
    have hb : P.qlen b ≤ Finset.univ.sup (fun i : Fin s => max (P.qlen i) (P.alen i)) :=
      (le_max_left ..).trans (Finset.le_sup (f := fun i : Fin s => max (P.qlen i) (P.alen i)) (Finset.mem_univ b))
    have hLength : P.qlen b ≤ max n (Finset.univ.sup fun i : Fin s => max (P.qlen i) (P.alen i)) :=
      hb.trans (le_max_right ..)
    change [n, b.val] ++ pack W q ++ pack W db = [n, b.val] ++ pack V q ++ pack V db
    rw [pack_eq_of_length_le hW hV (hLength.trans hWB) (hLength.trans hVB) q,
      pack_eq_of_length_le hW hV ((le_max_left ..).trans hWB) ((le_max_left ..).trans hVB) db]
  outputStable := by
    intro W V hW hV hWB hVB a
    have hb : P.alen a.1 ≤ Finset.univ.sup (fun i : Fin s => max (P.qlen i) (P.alen i)) :=
      (le_max_right ..).trans (Finset.le_sup (f := fun i : Fin s => max (P.qlen i) (P.alen i)) (Finset.mem_univ a.1))
    have hLength : P.alen a.1 ≤ max n (Finset.univ.sup fun i : Fin s => max (P.qlen i) (P.alen i)) :=
      hb.trans (le_max_right ..)
    exact pack_eq_of_length_le hW hV (hLength.trans hWB) (hLength.trans hVB) _

/-- The finite prefix of a design family that can determine the selected schemes. -/
private abbrev FallbackPrefix (t N : ℕ) :=
  (i : Fin N) → TimingSmallTreeDesigns i.val t

private noncomputable def extendFallback {t N : ℕ} (front : FallbackPrefix t N) :
    TimingFallbackFamily t :=
  fun n => if h : n < N then front ⟨n, h⟩ else fun _ => 0

private theorem timed_tree_family_eq_of_agree {small : SmallTreeConstructor} {t N : ℕ}
    (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (hTail : ∀ n ≥ N, depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε))
    {F G : TimingFallbackFamily t} (hF : F.Admissible ε) (hG : G.Admissible ε)
    (hAgree : ∀ n < N, F n = G n) {n : ℕ} (hn : 2 ≤ n) :
    timedTreeFamily small ht hε F hF hn = timedTreeFamily small ht hε G hG hn := by
  by_cases hR : depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε)
  · rw [timedTreeFamily_large small ht hε F hF hn hR, timedTreeFamily_large small ht hε G hG hn hR]
  · rw [timedTreeFamily_small small ht hε F hF hn hR, timedTreeFamily_small small ht hε G hG hn hR]
    have hN : n < N := by by_contra! h; exact hR (hTail n h)
    have hPair {DF DG : TimingSmallTreeDesigns n t} (hDF : DF.Admissible)
        (hDG : DG.Admissible) (he : DF = DG) :
        (small.scheme hn ht DF hDF, small.layout hn ht DF hDF) =
          (small.scheme hn ht DG hDG, small.layout hn ht DG hDG) := by
      subst DG
      rfl
    exact hPair _ _ (hAgree n hN)

/-- The table cost and address coefficient can be chosen before the supplied fallback family.
Only its prefix below the active threshold can affect the selected scheme. -/
theorem timed_tree_finite_rows_for (small : SmallTreeConstructor) {t N : ℕ} (ht : 2 ≤ t)
    {ε : ℝ} (hε : 0 < ε)
    (hTail : ∀ n ≥ N, depirTreeRange t ε (firstTreeStage n) (leastStage t ε hε))
    (selected : ℕ → Prop)
    (role : ∀ {n}, CommonPreprocessedPIRScheme n (t + 1) → FiniteRoleAt n) :
    ∃ K : ℕ, 1 < K ∧ finiteSizeMask N selected < K ∧
      ∀ (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε),
        ∃ rows : List (List ℕ × List ℕ), finiteRowsSteps rows + 1 ≤ K ∧
          ∀ {n W B : ℕ} (hn : 2 ≤ n), n < N → selected n → K ≤ B → n + B ≤ 2 ^ W →
            let R := role (timedTreeFamily small ht hε fallback hFallback hn).1
            ∀ a : R.Input,
              InputFits W (R.enc W a) ∧
              ((rows.find? (fun row => row.1 == R.enc W a)).map Prod.snd = some (R.out W a)) ∧
              ∀ row ∈ rows, row.1.length < B ∧ row.2.length < B ∧
                (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v) := by
  classical
  let Allowed := {p : FallbackPrefix t N // (extendFallback p).Admissible ε}
  let : Fintype Allowed := Fintype.ofFinite _
  have hRows (p : Allowed) := finite_role_rows_for N selected
    (fun {n} hn => role (timedTreeFamily small ht hε (extendFallback p.1) p.2 hn).1)
  choose rows A hA hMask hSpec using hRows
  let f (p : Allowed) := max (A p) (finiteRowsSteps (rows p) + 1)
  let K := max (2 + finiteSizeMask N selected) (Finset.univ.sup f)
  have hK (p : Allowed) : f p ≤ K :=
    (Finset.le_sup (f := f) (Finset.mem_univ p)).trans (le_max_right ..)
  refine ⟨K, (show 1 < 2 + finiteSizeMask N selected by omega).trans_le (le_max_left ..),
    (show finiteSizeMask N selected < 2 + finiteSizeMask N selected by omega).trans_le (le_max_left ..),
    ?_⟩
  intro fallback hFallback
  let front : FallbackPrefix t N := fun i => fallback i.val
  have hAgree (n : ℕ) (hn : n < N) : extendFallback front n = fallback n := by
    simp [extendFallback, hn, front]
  have hExtAdmissible : (extendFallback front).Admissible ε := by
    intro jStar hjStar n hn hR
    have he : jStar = leastStage t ε hε := hjStar.unique (least_timing_stage t ε hε)
    have hN : n < N := by
      by_contra! h
      rw [he] at hR
      exact hR (hTail n h)
    rw [hAgree n hN]
    exact hFallback jStar hjStar n hn hR
  let p : Allowed := ⟨front, hExtAdmissible⟩
  refine ⟨rows p, (le_max_right ..).trans (hK p), ?_⟩
  intro n W B hn hN hs hKB hW
  have he := timed_tree_family_eq_of_agree (small := small) ht hε hTail
    hExtAdmissible hFallback hAgree hn
  rw [← he]
  exact hSpec p hn hN hs ((le_max_left ..).trans ((hK p).trans hKB)) hW

end DesignPIR.Lib.RTreeTime
