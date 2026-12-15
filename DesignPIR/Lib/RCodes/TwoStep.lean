import DesignPIR.Defs.TwoStepRecursion
import DesignPIR.Statements.MultiServer
import DesignPIR.Statements.Designs
import DesignPIR.Lib.Compilers.Common
import DesignPIR.Lib.SServers.Recursion

/-! Two levels of answer recursion with a fixed stage design and the literal seed polynomial. -/

namespace DesignPIR.Lib.RCodes

open Finset SServers Compilers

/-- Pack a tuple of tables in the order specified by the query coordinates. -/
def tableEncoding {w k M : ℕ} (coord : Fin M ≃ Fin 2 × BoundedSubset w k) :
    (Fin 2 → RecursionTable w k) ≃ Bits M where
  toFun Y j := Y (coord j).1 (coord j).2
  invFun q r a := q (coord.symm (r, a))
  left_inv Y := by
    funext r a
    simp
  right_inv q := by
    funext j
    change q (coord.symm ((coord j).1, (coord j).2)) = q j
    rw [Prod.mk.eta, Equiv.symm_apply_apply]

/-- The four-server recursion on the supplied first design, with the seed polynomial
`y_univ` at the second level. Both placements and the full answer map are retained. -/
theorem exists_two_step_scheme (oneStep : Statements.lem_one_step_deg)
    (seedDesign : Statements.lem_seed_design) {n w width k : ℕ}
    (hn : 2 ≤ n) (hw : 1 ≤ w) (hwcard : n ≤ 2 ^ w) (hwidth : w ≤ width) (hk : 1 ≤ k)
    (G : MLPoly (Fin width)) (hG : IsDesign G) (hqG : G.HasQueryCap k) (haG : G.HasAnswerCap k) :
    let M := 2 * Fintype.card (BoundedSubset w k)
    ∃ (record : Fin n ↪ Bits w)
      (place₁ : (a : BoundedSubset w width) → a.val ↪ Fin width)
      (place₂ : (a : BoundedSubset w k) → a.val ↪ Fin k)
      (P : PIRScheme n 4) (answer : Bits n → Bits M → F2)
      (server : Fin 4 ≃ Bits 2) (seed : P.Seed ≃ (Fin 2 → RecursionTable w k))
      (coord : Fin M ≃ Fin 2 × BoundedSubset w k) (hQ : ∀ b, P.qlen b = M),
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
      P.HasCommonBitAnswer M answer ∧ P.UniformQueries ∧
      (∀ i ω b h, (P.query i ω).2 b (Fin.cast (hQ b).symm h) =
        seed ω (coord h).1 (coord h).2 +
          server b (coord h).1 * monomialTable (record i) (coord h).2) ∧
      ∀ db q, answer db q = twoStepRecursionAnswer record G place₁ place₂ db
        (fun r a => q (coord.symm (r, a))) := by
  classical
  dsimp only
  let M := 2 * Fintype.card (BoundedSubset w k)
  let widths : Fin 2 → ℕ := Fin.cases width (fun _ => k)
  let S : MLPoly (Fin k) := fun _ y => y univ
  let F : (j : Fin 2) → MLPoly (Fin (widths j)) := Fin.cases G (fun _ => S)
  let T : Fin 3 → ℕ := ![w, k, 0]
  have hS := seedDesign (Fin k) (by simpa only [Fintype.card_fin] using hk)
  rw [Fintype.card_fin] at hS
  have hLevel (j : Fin 2) : 1 ≤ widths j ∧ T j.castSucc ≤ widths j ∧
      IsDesign (F j) ∧ (F j).HasQueryCap k ∧ (F j).HasAnswerCap (T j.succ) := by
    fin_cases j
    · exact ⟨hw.trans hwidth, hwidth, hG, hqG, haG⟩
    · exact ⟨hk, le_rfl, hS.1, hS.2.1, hS.2.2.1⟩
  have hFw (j : Fin 2) := (hLevel j).2.1
  have hF (j : Fin 2) := (hLevel j).2.2.1
  have hFq (j : Fin 2) := (hLevel j).2.2.2.1
  have hFa (j : Fin 2) := (hLevel j).2.2.2.2
  have hplace (j : Fin 2) (a : BoundedSubset w (widths j)) :
      Nonempty (a.val ↪ Fin (widths j)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe, Fintype.card_fin] using a.property
  let place (j : Fin 2) (a : BoundedSubset w (widths j)) : a.val ↪ Fin (widths j) :=
    Classical.choice (hplace j a)
  obtain ⟨record⟩ : Nonempty (Fin n ↪ Bits w) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_fin, card_bits] using hwcard
  let coord : Fin M ≃ Fin 2 × BoundedSubset w k :=
    (Fintype.equivFinOfCardEq (by simp [M])).symm
  let server : Fin 4 ≃ Bits 2 := (Fintype.equivFinOfCardEq (card_bits 2)).symm
  let pack := tableEncoding coord
  let query (i : Fin n) (b : Fin 4) : (Fin 2 → RecursionTable w k) ≃ Bits M :=
    (Equiv.addRight (fun j => server b j • monomialTable (record i))).trans pack
  let answer (db : Bits n) (q : Bits M) : F2 :=
    cubeCoeff (recursionStage record widths F place db (Fin.last 2) (pack.symm q)) ∅
  let P : PIRScheme n 4 :=
    bitScheme (Fin 2 → RecursionTable w k) (fun _ => M) (fun i Y b => query i b Y)
      (fun _ => answer)
  refine ⟨record, place 0, place 1, P, answer, server, Equiv.refl _, coord, fun _ => rfl,
    ?_, ?_, ?_, bitScheme_xorReconstruction _ _ _ _, ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩,
    ?_, fun _ _ _ _ => rfl, ?_⟩
  · apply bitScheme_correct
    intro db i Y
    have hstage (b : Fin 4) :
        answer db (query i b Y) =
          recursionStage record widths F place db (Fin.last 2)
            (shiftedPrefix Y (record i) (Fin.last 2) (server b)) (record i) := by
      change cubeCoeff (recursionStage record widths F place db (Fin.last 2)
        (pack.symm (pack (shiftedPrefix Y (record i) (Fin.last 2) (server b))))) ∅ = _
      rw [pack.symm_apply_apply]
      exact (cube_eq_of_degree_le_zero
        (recursion_stage_degree record widths F place T rfl hFa db (Fin.last 2) _) _).symm
    calc
      _ = ∑ b : Bits 2, recursionStage record widths F place db (Fin.last 2)
          (shiftedPrefix Y (record i) (Fin.last 2) b) (record i) :=
        Fintype.sum_equiv server _ _ hstage
      _ = initialCube record db (record i) :=
        sum_recursion_stage record widths F place T rfl hFw hF hFq hFa db Y
          (record i) (Fin.last 2)
      _ = db i := initial_cube_record record db i
  · apply tPrivate_one_of_seed_equiv
    intro b i i'
    exact ⟨(query i b).trans (query i' b).symm,
      fun Y => ((query i' b).apply_symm_apply (query i b Y)).symm⟩
  · apply bitScheme_linearAnswers
    intro b q
    let tables := pack.symm q
    let g (j : Fin 3) (db : Bits n) :=
      recursionStage record widths F place db j
        (fun p => tables (p.castLE (Nat.le_of_lt_succ j.isLt)))
    have hstep (j : Fin 2) (db : Bits n) :
        cubeDeg (g j.castSucc db) ≤ (widths j : WithBot ℕ) ∧
        g j.succ db = answerRecursionStep (F j) (place j) (tables j)
          (fun a => cubeCoeff (g j.castSucc db) a.val) :=
      ⟨(recursion_stage_degree record widths F place T rfl hFa db _ _).trans
        (WithBot.coe_le_coe.mpr (hFw j)), rfl⟩
    have hlin := (oneStep w hw).2 n 2 hn record widths (fun _ => k) F place tables
      (fun j => ⟨(hLevel j).1, hk, hF j, hFq j⟩) g (fun _ _ => rfl) hstep (Fin.last 2)
    exact ⟨fun db db' => congrFun (hlin.map_add db db') ∅,
      fun c db => congrFun (hlin.map_smul c db) ∅⟩
  · intro b i q
    have hfiber : (univ.filter fun Y : P.Seed => (P.query i Y).2 b = q).card = 1 := by
      apply Finset.card_eq_one.mpr
      refine ⟨(query i b).symm q, ?_⟩
      ext Y
      simp only [mem_filter, mem_univ, true_and]
      exact ((query i b).eq_symm_apply).symm.trans Finset.mem_singleton.symm
    rw [hfiber, Nat.mul_one]
    exact (Fintype.card_congr pack).symm
  · intro db q
    rfl

end DesignPIR.Lib.RCodes
