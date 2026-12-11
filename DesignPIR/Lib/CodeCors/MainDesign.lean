import DesignPIR.Statements.Main
import DesignPIR.Lib.Main.CommunicationBound
import DesignPIR.Lib.DesignToPir.Scheme

/-! Binary design queries, their selectors, and their eventual length bound. -/

namespace DesignPIR.Lib.CodeCors

open Finset Filter Asymptotics
open Lib.DesignToPir

noncomputable section

theorem exists_bounded_design (main : Statements.thm_main_design) :
    ∃ (K : ℝ) (n₀ : ℕ), 0 < K ∧ ∀ n : ℕ, n₀ + 2 ≤ n →
      ∃ (w : ℕ) (G : MLPoly (Fin w)) (_e : Fin n ↪ Bits w), IsDesign G ∧
        ((cost 2 G.querySets + cost 2 G.answerSets : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (K * loglog n ^ 2) := by
  obtain ⟨f, hf, hdesign⟩ := main
  have hLittle := Lib.Main.add_one_isLittleO_of_isBigO hf
  obtain ⟨n₀, hbound⟩ := eventually_atTop.mp (hLittle.bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨|gamma 24 / 2| + 1, n₀, by positivity, ?_⟩
  intro n hn
  have hn₂ : 2 ≤ n := by omega
  obtain ⟨w, hw, G, hG, hcost⟩ := hdesign n hn₂
  have hnp : 0 < (n : ℝ) := by positivity
  have hn_pow : n ≤ 2 ^ w := by
    have h := (Real.logb_le_iff_le_rpow (by norm_num) hnp).mp hw
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Bits w) := by
    simpa [Bits, ZMod.card] using hn_pow
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨w, G, e, hG, ?_⟩
  by_cases hzero : cost 2 G.querySets + cost 2 G.answerSets = 0
  · rw [hzero, Nat.cast_zero]
    positivity
  have hpos : 0 < ((cost 2 G.querySets + cost 2 G.answerSets : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
  apply (Real.logb_le_iff_le_rpow (by norm_num) hpos).mp
  have hb := hbound n (by omega)
  have hf' : f n ≤ loglog n ^ 2 := by
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (loglog n)), one_mul] at hb
    linarith [le_abs_self (f n + 1)]
  push_cast
  calc
    _ ≤ gamma 24 / 2 * loglog n ^ 2 + f n := hcost
    _ ≤ |gamma 24 / 2| * loglog n ^ 2 + loglog n ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hf'
    _ = _ := by ring

private def encode {w : ℕ} (D : Finset (Finset (Fin w))) (Y : Tables D) :
    Bits (cost 2 D) :=
  Y ∘ (Fintype.equivFinOfCardEq (card_coordinate D)).symm

variable {n w : ℕ} (G : MLPoly (Fin w)) (e : Fin n ↪ Bits w)

abbrev designScheme : PIRScheme n 2 := scheme G G.querySets G.answerSets e

def designShift (i : Fin n) : Bits (cost 2 G.querySets) :=
  encode G.querySets (selector (e i))

def designSelect (i : Fin n) : Bits (cost 2 G.answerSets) :=
  encode G.answerSets (selector (e i))

def designReply (db : Bits n) (q : Bits (cost 2 G.querySets)) : Bits (cost 2 G.answerSets) :=
  (designScheme G e).answer 0 db q

theorem design_reply (b : Fin 2) (db : Bits n) (q : Bits (cost 2 G.querySets)) :
    (designScheme G e).answer b db q = designReply G e db q :=
  rfl

theorem design_reconstruct (i : Fin n) (ans : Fin 2 → Bits (cost 2 G.answerSets)) :
    (designScheme G e).reconstruct i ans = ∑ b, dotProduct (designSelect G e i) (ans b) := by
  change (∑ b : Fin 2, selectAnswer (e i)
    (ans b ∘ Fintype.equivFinOfCardEq (card_coordinate G.answerSets))) = _
  apply Finset.sum_congr rfl
  intro b _
  unfold selectAnswer dotProduct designSelect encode
  apply Fintype.sum_equiv (Fintype.equivFinOfCardEq (card_coordinate G.answerSets))
  intro j
  simp

theorem design_shift_identity (hG : IsDesign G) (db : Bits n) (i : Fin n)
    (Y : Bits (cost 2 G.querySets)) :
    dotProduct (designSelect G e i) (designReply G e db (Y + designShift G e i)) +
      dotProduct (designSelect G e i) (designReply G e db Y) = db i := by
  have h := scheme_correct G hG G.querySets G.answerSets (Subset.refl _) (Subset.refl _) e db i Y
  change (designScheme G e).reconstruct i
    (fun b => designReply G e db (if b = 0 then Y else Y + designShift G e i)) = db i at h
  rw [design_reconstruct] at h
  simpa only [Fin.sum_univ_two, show (1 : Fin 2) ≠ 0 by decide, ite_false, ite_true, add_comm] using h

theorem design_shift_ne_zero (hG : IsDesign G) (i : Fin n) : designShift G e i ≠ 0 := by
  intro hz
  have h := design_shift_identity G e hG (fun _ => 1) i 0
  simp [hz, CharTwo.add_self_eq_zero] at h

theorem design_select_ne_zero (hG : IsDesign G) (i : Fin n) : designSelect G e i ≠ 0 := by
  intro hz
  have h := design_shift_identity G e hG (fun _ => 1) i 0
  simp [hz, dotProduct] at h

end

end DesignPIR.Lib.CodeCors
