import DesignPIR.Lib.LoglogServers.Level
import DesignPIR.Lib.LoglogServers.Bounds

/-! The PIR scheme whose servers evaluate prefixes of the one-sided recursion. -/

namespace DesignPIR.Lib.LoglogServers

open Finset SServers

variable {n w R : ℕ}

private def initialCubeLinear (record : Fin n ↪ Bits w) : Bits n →ₗ[F2] (Bits w → F2) where
  toFun := initialCube record
  map_add' a b := by
    funext x
    simp only [initialCube, Pi.add_apply]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp [*]
  map_smul' c a := by
    funext x
    simp only [initialCube, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => by split <;> simp [*]

/-- The level-`j` polynomial, as a linear map of the database, uses only the first `j` tables. -/
private noncomputable def oneSidedStage (record : Fin n ↪ Bits w)
    (T : Fin (R + 1) → ℕ) (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (place : (j : Fin R) → (s : BoundedSubset w (T j.castSucc)) → s.val ↪ Fin (T j.castSucc)) :
    (j : Fin (R + 1)) → (Fin j.val → RecursionTable w 2) → Bits n →ₗ[F2] (Bits w → F2) :=
  Fin.induction (fun _ => initialCubeLinear record) fun j prev Y =>
    (oneSidedResidual (f j) (place j) (Y (Fin.last j.val))).comp
      ((boundedCoefficients w (T j.castSucc)).comp (prev (Y ∘ Fin.castSucc)))

private def tablePrefix (Y : Fin R → RecursionTable w 2) (b : Fin (R + 1)) :
    Fin b.val → RecursionTable w 2 :=
  fun p => Y (p.castLE (Nat.le_of_lt_succ b.isLt))

private noncomputable def tableBitsEquiv (w d : ℕ) :
    (Fin d → RecursionTable w 2) ≃ Bits (d * (1 + w + w.choose 2)) :=
  let e := Fintype.equivFinOfCardEq (card_quadratic_recursion_indices w)
  let e' := (Equiv.prodCongr (Equiv.refl (Fin d)) e).trans finProdFinEquiv
  (Equiv.curry (Fin d) (BoundedSubset w 2) F2).symm.trans (e'.arrowCongr (Equiv.refl F2))

private structure PathServer (n w R : ℕ) where
  count : ℕ
  tables : Bits w → (Fin R → RecursionTable w 2) → Fin count → RecursionTable w 2
  bit : (Fin count → RecursionTable w 2) → Bits n →ₗ[F2] F2

private noncomputable def lastServer (record : Fin n ↪ Bits w)
    (T : Fin (R + 1) → ℕ) (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (place : (j : Fin R) → (s : BoundedSubset w (T j.castSucc)) → s.val ↪ Fin (T j.castSucc)) :
    PathServer n w R where
  count := R
  tables := fun _ Y => Y
  bit := fun Y => (LinearMap.proj (0 : Bits w)).comp
    (oneSidedStage record T f place (Fin.last R) Y)

private noncomputable def innerServer (record : Fin n ↪ Bits w)
    (T : Fin (R + 1) → ℕ) (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (place : (j : Fin R) → (s : BoundedSubset w (T j.castSucc)) → s.val ↪ Fin (T j.castSucc))
    (j : Fin R) : PathServer n w R where
  count := j.val + 1
  tables := fun x Y => Fin.snoc (tablePrefix Y j.castSucc) (Y j + monomialTable x)
  bit := fun Y => (oneSidedScalar (f j) (place j) (Y (Fin.last j.val))).comp
    ((boundedCoefficients w (T j.castSucc)).comp
      (oneSidedStage record T f place j.castSucc (Y ∘ Fin.castSucc)))

private noncomputable def pathServer (record : Fin n ↪ Bits w)
    (T : Fin (R + 1) → ℕ) (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (place : (j : Fin R) → (s : BoundedSubset w (T j.castSucc)) → s.val ↪ Fin (T j.castSucc)) :
    Fin (R + 1) → PathServer n w R :=
  Fin.lastCases (lastServer record T f place) (innerServer record T f place)

private noncomputable abbrev pathScheme (record : Fin n ↪ Bits w)
    (server : Fin (R + 1) → PathServer n w R) : PIRScheme n (R + 1) where
  Seed := Fin R → RecursionTable w 2
  State := Unit
  qlen b := (server b).count * (1 + w + w.choose 2)
  alen _ := 1
  query i Y := ((), fun b => tableBitsEquiv w (server b).count ((server b).tables (record i) Y))
  answer b db q := fun _ => (server b).bit ((tableBitsEquiv w (server b).count).symm q) db
  reconstruct _ a := ∑ b, ∑ j, a b j

private theorem pathScheme_linear (record : Fin n ↪ Bits w)
    (server : Fin (R + 1) → PathServer n w R) :
    (pathScheme record server).LinearAnswers := by
  intro b q
  let L : Bits n →ₗ[F2] F2 := (server b).bit ((tableBitsEquiv w (server b).count).symm q)
  constructor
  · intro a a'
    exact congrArg (fun z : F2 => fun _ : Fin 1 => z) (map_add L a a')
  · intro c a
    exact congrArg (fun z : F2 => fun _ : Fin 1 => z) (map_smul L c a)

private theorem pathScheme_private (record : Fin n ↪ Bits w)
    (server : Fin (R + 1) → PathServer n w R)
    (hserver : ∀ b x x', ∃ e : (Fin R → RecursionTable w 2) ≃ (Fin R → RecursionTable w 2),
      ∀ Y, (server b).tables x Y = (server b).tables x' (e Y)) :
    (pathScheme record server).TPrivate 1 := by
  classical
  intro K hK i i' v
  by_cases h : K.Nonempty
  · obtain ⟨b, hb⟩ := h
    obtain ⟨e, he⟩ := hserver b (record i) (record i')
    apply card_equiv e
    intro Y
    have hquery : (pathScheme record server).coalitionQuery K i Y =
        (pathScheme record server).coalitionQuery K i' (e Y) := by
      funext j
      have hj : j.val = b := Finset.card_le_one_iff.mp hK j.property hb
      subst b
      exact congrArg (tableBitsEquiv w (server j.val).count) (he Y)
    simpa only [mem_filter, mem_univ, true_and] using Iff.of_eq (congrArg (· = v) hquery)
  · have hquery (Y : (pathScheme record server).Seed) :
        (pathScheme record server).coalitionQuery K i Y =
          (pathScheme record server).coalitionQuery K i' Y := by
      funext j
      exact (h ⟨j.val, j.property⟩).elim
    simp only [hquery]

private theorem pathServer_tabled_queries (record : Fin n ↪ Bits w)
    (T : Fin (R + 1) → ℕ) (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (place : (j : Fin R) → (s : BoundedSubset w (T j.castSucc)) → s.val ↪ Fin (T j.castSucc)) :
    ∀ b x x', ∃ e : (Fin R → RecursionTable w 2) ≃ (Fin R → RecursionTable w 2),
      ∀ Y, (pathServer record T f place b).tables x Y =
        (pathServer record T f place b).tables x' (e Y) := by
  classical
  intro b x x'
  cases b using Fin.lastCases with
  | last =>
    refine ⟨Equiv.refl _, fun Y => ?_⟩
    have he : pathServer record T f place (Fin.last R) = lastServer record T f place :=
      Fin.lastCases_last
    rw [he]
    rfl
  | cast j =>
    let Δ : Fin R → RecursionTable w 2 :=
      Function.update 0 j (monomialTable x + monomialTable x')
    refine ⟨Equiv.addRight Δ, fun Y => ?_⟩
    have he : pathServer record T f place j.castSucc = innerServer record T f place j :=
      Fin.lastCases_castSucc j
    rw [he]
    change Fin.snoc (α := fun _ : Fin (j.val + 1) => RecursionTable w 2)
        (tablePrefix Y j.castSucc) (Y j + monomialTable x) =
      Fin.snoc (tablePrefix (Y + Δ) j.castSucc) ((Y + Δ) j + monomialTable x')
    have heq : tablePrefix (Y + Δ) j.castSucc = tablePrefix Y j.castSucc := by
      funext p
      have hp : (p.castLE (Nat.le_of_lt_succ j.castSucc.isLt) : Fin R) ≠ j := by
        intro h
        have hp' := congrArg Fin.val h
        have := p.isLt
        simp only [Fin.val_castLE, Fin.val_castSucc] at hp' this
        omega
      simp only [tablePrefix, Pi.add_apply, Δ, Function.update_of_ne hp, Pi.zero_apply, add_zero]
    rw [heq]
    simp only [Pi.add_apply, Δ, Function.update_self, add_assoc, ZModModule.add_self, add_zero]

private theorem sum_edges_add_last (g : Fin (R + 1) → F2) :
    (∑ j : Fin R, (g j.castSucc + g j.succ)) + g (Fin.last R) = g 0 := by
  rw [sum_add_distrib]
  have heq := (Fin.sum_univ_castSucc g).symm.trans (Fin.sum_univ_succ g)
  calc
    _ = ((∑ j : Fin R, g j.castSucc) + g (Fin.last R)) + ∑ j : Fin R, g j.succ := by ac_rfl
    _ = (g 0 + ∑ j : Fin R, g j.succ) + ∑ j : Fin R, g j.succ := by rw [heq]
    _ = g 0 := by rw [add_assoc, ZModModule.add_self, add_zero]

private theorem oneSidedStage_degree (record : Fin n ↪ Bits w)
    (T : Fin (R + 1) → ℕ) (h0 : T 0 = w)
    (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (place : (j : Fin R) → (s : BoundedSubset w (T j.castSucc)) → s.val ↪ Fin (T j.castSucc))
    (hf : ∀ j, IsOneSidedStep (f j) (T j.succ)) (db : Bits n) (Y : Fin R → RecursionTable w 2) :
    ∀ j, cubeDeg (oneSidedStage record T f place j (tablePrefix Y j) db) ≤ (T j : WithBot ℕ) := by
  intro j
  induction j using Fin.induction with
  | zero =>
    change cubeDeg (initialCube record db) ≤ (T 0 : WithBot ℕ)
    rw [h0]
    exact cube_deg_le_dimension _
  | succ j ih =>
    let g := oneSidedStage record T f place j.castSucc (tablePrefix Y j.castSucc) db
    have h := (one_sided_level (hf j) (place j) (Y j) g ih).1
    exact h

set_option maxHeartbeats 700000 in
private theorem pathScheme_correct (record : Fin n ↪ Bits w)
    (T : Fin (R + 1) → ℕ) (h0 : T 0 = w) (hR : T (Fin.last R) = 0)
    (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (place : (j : Fin R) → (s : BoundedSubset w (T j.castSucc)) → s.val ↪ Fin (T j.castSucc))
    (hf : ∀ j, IsOneSidedStep (f j) (T j.succ)) :
    (pathScheme record (pathServer record T f place)).Correct (pirTask n) := by
  intro db i Y
  let x := record i
  let g (j : Fin (R + 1)) := oneSidedStage record T f place j (tablePrefix Y j) db
  let s := pathServer record T f place
  change (∑ b : Fin (R + 1), ∑ _ : Fin 1, (s b).bit
    ((tableBitsEquiv w (s b).count).symm (tableBitsEquiv w (s b).count ((s b).tables x Y))) db)
      = db i
  simp only [Equiv.symm_apply_apply, Fin.sum_univ_one]
  rw [Fin.sum_univ_castSucc]
  have hstep (j : Fin R) : (s j.castSucc).bit ((s j.castSucc).tables x Y) db =
      g j.castSucc x + g j.succ x := by
    have he : s j.castSucc = innerServer record T f place j := Fin.lastCases_castSucc j
    rw [he]
    simp only [innerServer, LinearMap.comp_apply, Fin.snoc_last]
    have hpre : (Fin.snoc (tablePrefix Y j.castSucc) (Y j + monomialTable x)) ∘ Fin.castSucc =
        tablePrefix Y j.castSucc := by
      funext p
      exact Fin.snoc_castSucc _ _ _
    rw [hpre]
    have hdeg := oneSidedStage_degree record T h0 f place hf db Y j.castSucc
    have heq := (one_sided_level (hf j) (place j) (Y j) (g j.castSucc) hdeg).2 x
    change g j.succ x + _ = g j.castSucc x at heq
    rw [← heq, add_right_comm, ZModModule.add_self, zero_add]
  have hlast : (s (Fin.last R)).bit ((s (Fin.last R)).tables x Y) db = g (Fin.last R) x := by
    have hdeg := oneSidedStage_degree record T h0 f place hf db Y (Fin.last R)
    rw [hR] at hdeg
    have hc := cube_eq_of_degree_le_zero hdeg
    have he : s (Fin.last R) = lastServer record T f place := Fin.lastCases_last
    rw [he]
    change g (Fin.last R) 0 = g (Fin.last R) x
    exact (hc 0).trans (hc x).symm
  simp only [hstep, hlast]
  exact (sum_edges_add_last (fun j => g j x)).trans (initial_cube_record record db i)

/-- A chain of one-sided steps yields the PIR scheme with the prescribed prefix lengths,
uniform table seed, and XOR reconstruction. -/
theorem exists_one_sided_scheme (n w R : ℕ) (hn : n ≤ 2 ^ w)
    (T : Fin (R + 1) → ℕ) (h0 : T 0 = w) (hR : T (Fin.last R) = 0)
    (f : (j : Fin R) → QuadraticTable (T j.castSucc) → F2)
    (hf : ∀ j, IsOneSidedStep (f j) (T j.succ)) :
    let N := 1 + w + w.choose 2
    ∃ P : PIRScheme n (R + 1),
      P.Correct (pirTask n) ∧ P.TPrivate 1 ∧ P.LinearAnswers ∧ P.XorReconstruction ∧
      (∀ j : Fin R, P.qlen j.castSucc = (j.val + 1) * N) ∧
      P.qlen (Fin.last R) = R * N ∧
      Fintype.card P.Seed = 2 ^ (R * N) ∧
      P.comm ≤ (R + 1) * (R * N + 1) := by
  classical
  obtain ⟨record⟩ : Nonempty (Fin n ↪ Bits w) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin, card_bits] using hn)
  let place (j : Fin R) (s : BoundedSubset w (T j.castSucc)) : s.val ↪ Fin (T j.castSucc) :=
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin]
      using s.property)).some
  let server := pathServer record T f place
  let P := pathScheme record server
  have hcast (j : Fin R) : P.qlen j.castSucc = (j.val + 1) * (1 + w + w.choose 2) := by
    simp [P, server, pathServer, innerServer, lastServer]
  have hlast : P.qlen (Fin.last R) = R * (1 + w + w.choose 2) := by
    simp [P, server, pathServer, lastServer]
  refine ⟨P, pathScheme_correct record T h0 hR f place hf,
    pathScheme_private record server (pathServer_tabled_queries record T f place),
    pathScheme_linear record server, ⟨fun _ => rfl, fun _ _ => rfl⟩, hcast, hlast, ?_, ?_⟩
  · exact (Fintype.card_congr (tableBitsEquiv w R)).trans (card_bits _)
  · let A := R * (1 + w + w.choose 2) + 1
    calc
      P.comm ≤ ∑ _ : Fin (R + 1), A := by
        apply sum_le_sum
        intro b _
        change P.qlen b + 1 ≤ A
        cases b using Fin.lastCases with
        | last => rw [hlast]
        | cast j =>
          rw [hcast]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt j.isLt)) 1
      _ = _ := by simp [A]

end DesignPIR.Lib.LoglogServers
