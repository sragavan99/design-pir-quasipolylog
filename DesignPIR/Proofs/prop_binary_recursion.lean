import DesignPIR.Lib.SServers.Recursion
import DesignPIR.Proofs.lem_one_step_deg
import DesignPIR.Proofs.lem_seed_design

namespace DesignPIR

open Finset
open Lib.SServers

private theorem filter_fiber_card_one {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (hf : Function.Bijective f) (b : B) :
    (univ.filter fun a => f a = b).card = 1 := by
  classical
  obtain ⟨a, ha⟩ := hf.surjective b
  rw [Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext a'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [← ha, hf.injective.eq_iff]

private theorem tPrivate_one_of_query_bijective {DB Tgt Val : Type} {s : ℕ}
    (P : Scheme DB Tgt Val s)
    (h : ∀ i b, Function.Bijective (fun ω => (P.query i ω).2 b)) : P.TPrivate 1 := by
  classical
  intro K hK i i' v
  by_cases hE : K = ∅
  · subst K
    have he (i : Tgt) (ω : P.Seed) : P.coalitionQuery ∅ i ω = v :=
      funext fun c => (Finset.notMem_empty _ c.2).elim
    simp only [he]
  · obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    have hKb : K = {b} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hb, fun c hc => by
        by_contra hne
        have hle : ({b, c} : Finset (Fin s)).card ≤ K.card :=
          Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hb, Finset.singleton_subset_iff.mpr hc⟩)
        rw [Finset.card_pair (fun e => hne e.symm)] at hle
        omega⟩
    subst K
    let c : ({b} : Finset (Fin s)) := ⟨b, by simp⟩
    have hg (j : Tgt) (ω : P.Seed) :
        P.coalitionQuery {b} j ω = v ↔ (P.query j ω).2 b = v c := by
      constructor
      · intro e
        exact congrFun e c
      · intro e
        funext d
        have hd : d = c := Subtype.ext (Finset.mem_singleton.mp d.property)
        subst d
        exact e
    simp_rw [hg]
    rw [filter_fiber_card_one _ (h i b), filter_fiber_card_one _ (h i' b)]

private noncomputable def tableEncoding {w k R M : ℕ}
    (coord : Fin M ≃ Fin R × BoundedSubset w k) :
    (Fin R → RecursionTable w k) ≃ Bits M where
  toFun Y j := Y (coord j).1 (coord j).2
  invFun q i a := q (coord.symm (i, a))
  left_inv Y := by
    funext i a
    simp
  right_inv q := by
    funext j
    change q (coord.symm ((coord j).1, (coord j).2)) = q j
    rw [Prod.mk.eta, Equiv.symm_apply_apply]

theorem prop_binary_recursion : Statements.prop_binary_recursion := by
  classical
  intro w k R hw hk _ T h0 hlast hdesign n hn hncard
  have hlevels (j : Fin R) : ∃ w' : ℕ, 1 ≤ w' ∧ T j.castSucc ≤ w' ∧
      ∃ F : MLPoly (Fin w'), IsDesign F ∧ F.HasQueryCap k ∧ F.HasAnswerCap (T j.succ) := by
    obtain ⟨w', hw', F, hF, hFquery, hFanswer⟩ := hdesign j
    cases w' with
    | zero =>
      have hs : 1 ≤ Fintype.card (Fin 1) := by simp
      let seed : MLPoly (Fin 1) := fun _ y => y univ
      have hseed := lem_seed_design (Fin 1) hs
      refine ⟨1, le_rfl, by omega, seed, hseed.1, ?_, ?_⟩
      · intro a ha
        exact (hseed.2.1 a ha).trans (by simpa using hk)
      · intro a ha
        exact (hseed.2.2.1 a ha).trans (Nat.zero_le _)
    | succ w' =>
      exact ⟨w' + 1, Nat.succ_pos _, hw', F, hF, hFquery, hFanswer⟩
  choose width hwpos hwidth F hF hFquery hFanswer using hlevels
  have hplace (j : Fin R) (a : BoundedSubset w (width j)) :
      Nonempty (a.val ↪ Fin (width j)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe, Fintype.card_fin] using a.property
  let place (j : Fin R) (a : BoundedSubset w (width j)) : a.val ↪ Fin (width j) :=
    Classical.choice (hplace j a)
  obtain ⟨record⟩ : Nonempty (Fin n ↪ Bits w) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fin, card_bits] using hncard
  let M := R * Fintype.card (BoundedSubset w k)
  let coord : Fin M ≃ Fin R × BoundedSubset w k :=
    (Fintype.equivFinOfCardEq (by simp [M])).symm
  let server : Fin (2 ^ R) ≃ Bits R := (Fintype.equivFinOfCardEq (card_bits R)).symm
  let queryTables (i : Fin n) (b : Fin (2 ^ R)) (Y : Fin R → RecursionTable w k) :
      Fin R → RecursionTable w k :=
    fun j => Y j + server b j • monomialTable (record i)
  let answer (db : Bits n) (q : Bits M) : F2 :=
    cubeCoeff (recursionStage record width F place db (Fin.last R) ((tableEncoding coord).symm q)) ∅
  let P : PIRScheme n (2 ^ R) :=
    { Seed := Fin R → RecursionTable w k
      State := Unit
      qlen := fun _ => M
      alen := fun _ => 1
      query := fun i Y => ((), fun b => tableEncoding coord (queryTables i b Y))
      answer := fun _ db q _ => answer db q
      reconstruct := fun _ a => ∑ b, ∑ j, a b j }
  have hbij (i : Fin n) (b : Fin (2 ^ R)) :
      Function.Bijective (fun Y => (P.query i Y).2 b) := by
    change Function.Bijective (fun Y => tableEncoding coord (queryTables i b Y))
    exact (tableEncoding coord).bijective.comp
      (Equiv.addRight (fun j => server b j • monomialTable (record i))).bijective
  refine ⟨P, ?_, tPrivate_one_of_query_bijective P hbij, ?_, ⟨fun _ => rfl, fun _ _ => rfl⟩,
    ?_, Nat.mul_le_mul_left R (card_boundedSubset_le w k), ?_⟩
  · intro db i Y
    change (∑ b : Fin (2 ^ R), ∑ _ : Fin 1,
      answer db (tableEncoding coord (queryTables i b Y))) = db i
    simp only [Fin.sum_univ_one, answer, Equiv.symm_apply_apply]
    have hstage (b : Fin (2 ^ R)) :
        cubeCoeff (recursionStage record width F place db (Fin.last R) (queryTables i b Y)) ∅ =
          recursionStage record width F place db (Fin.last R)
            (shiftedPrefix Y (record i) (Fin.last R) (server b)) (record i) := by
      have hdegree := recursion_stage_degree record width F place T h0 hFanswer db (Fin.last R)
        (queryTables i b Y)
      rw [hlast] at hdegree
      exact (cube_eq_of_degree_le_zero hdegree (record i)).symm
    calc
      _ = ∑ b : Bits R, recursionStage record width F place db (Fin.last R)
          (shiftedPrefix Y (record i) (Fin.last R) b) (record i) :=
        Fintype.sum_equiv server _ _ hstage
      _ = initialCube record db (record i) :=
        sum_recursion_stage record width F place T h0 hwidth hF hFquery hFanswer db Y
          (record i) (Fin.last R)
      _ = db i := initial_cube_record record db i
  · intro b q
    let tables := (tableEncoding coord).symm q
    let g (j : Fin (R + 1)) (db : Bits n) :=
      recursionStage record width F place db j
        (fun p => tables (p.castLE (Nat.le_of_lt_succ j.isLt)))
    have hstep (j : Fin R) (db : Bits n) :
        cubeDeg (g j.castSucc db) ≤ (width j : WithBot ℕ) ∧
        g j.succ db = answerRecursionStep (F j) (place j) (tables j)
          (fun a => cubeCoeff (g j.castSucc db) a.val) := by
      constructor
      · exact (recursion_stage_degree record width F place T h0 hFanswer db _ _).trans
          (WithBot.coe_le_coe.mpr (hwidth j))
      · rfl
    have hlin := (lem_one_step_deg w hw).2 n R hn record width (fun _ => k) F place tables
      (fun j => ⟨hwpos j, hk, hF j, hFquery j⟩) g (fun _ _ => rfl) hstep (Fin.last R)
    refine ⟨fun x y => funext fun a => ?_, fun c x => funext fun a => ?_⟩
    · exact congrFun (hlin.map_add x y) ∅
    · exact congrFun (hlin.map_smul c x) ∅
  · intro b i q
    rw [filter_fiber_card_one _ (hbij i b), Nat.mul_one]
    exact (Fintype.card_congr (tableEncoding coord)).symm
  · refine ⟨answer, ⟨fun _ => rfl, fun _ => rfl, ?_⟩,
      record, server, Equiv.refl _, coord, fun _ => rfl, ?_⟩
    · intro b db q
      rfl
    · intro i Y b j
      rfl

end DesignPIR
