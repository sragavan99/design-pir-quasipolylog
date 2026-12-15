import DesignPIR.Lib.RTwoTime.FiniteExtension
import DesignPIR.Lib.RTwoTime.PaddedWidths
import DesignPIR.Lib.RTimingFacts.Two
import DesignPIR.Lib.TwoMain.ClientInputs

/-! Exact finite branches for the common two-server layout. -/

namespace DesignPIR.Lib.RTwoTime

open Cslib.WordRAM DesignPIR.WordRAM RTimingFacts RTreeTime

private theorem commonTwo_dlen_pos (n jStar : ℕ) (hjStar : 1 ≤ jStar) :
    0 < (commonTwoScheme n jStar hjStar).dlen := by
  rw [commonTwoScheme_dlen, TwoBuild.storedLength]
  split
  · unfold TwoBuild.denseLength
    exact Nat.mul_pos (Nat.two_pow_pos _)
      (Nat.two_pow_pos _ |>.trans_le (TwoMain.client_shift_bases_le (firstTreeStage n)).2)
  · rw [TwoBuild.paddedLength, TwoServers.padded_length_eq]
    exact Nat.two_pow_pos _

set_option maxHeartbeats 800000 in
/-- The finite family consists of the same common scheme at each database size.
Its packed input and output are width-stable once both bit strings fit a word. -/
theorem twoPrep_of_paddedTail (jStar : ℕ) (hjStar : 1 ≤ jStar)
    {N Kspace : ℕ} {Ktime : ℝ} {tail : Code Basis.standard 160} (out : Fin 160)
    (hTail : ∀ n ≥ N, ∀ W L : ℕ,
      let P := commonTwoScheme n jStar hjStar
      Kspace * (n + P.dlen) ≤ L → n + L ≤ 2 ^ W → ∀ db : Bits n,
        let input := [n] ++ pack W db
        let result := pack W (P.prep db)
        InputFits W input ∧ ∀ (x : Data 160), x.mem = (Data.init input : Data 160).mem →
          ∃ y steps, ExecBoundedExact W L tail x y steps ∧
            steps + 1 ≤ ⌊Ktime * (P.dlen : ℝ) * Real.logb 2 n⌋₊ ∧
            outputList y.mem (y.regs out) = result ∧ y.regs out + result.length < L) :
    ∃ (Kprep Kaddr : ℝ) (pP : Program Basis.standard 160), ∀ n ≥ 2,
      let P := commonTwoScheme n jStar hjStar
      PrepWithinAddressBound pP P (storedAddressBound n P.dlen Kaddr)
        ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ := by
  let P (n : ℕ) := commonTwoScheme n jStar hjStar
  let enc (n W : ℕ) (db : Bits n) := [n] ++ pack W db
  let result (n W : ℕ) (db : Bits n) := pack W ((P n).prep db)
  let space (n : ℕ) := n + (P n).dlen
  let work (n : ℕ) : ℝ := ((P n).dlen : ℝ) * Real.logb 2 n
  obtain ⟨W₀, hW₀, hFin⟩ := exists_finite_width N (fun n => max n (P n).dlen)
  have hStable : ∀ n < N, ∀ W ≥ W₀, ∀ db,
      enc n W db = enc n W₀ db ∧ result n W db = result n W₀ db := by
    intro n hn W hW db
    have hPos := hW₀.trans_le hW
    have hn₀ := (le_max_left n (P n).dlen).trans (hFin n hn)
    have hd₀ := (le_max_right n (P n).dlen).trans (hFin n hn)
    dsimp only [enc, result]
    rw [pack_eq_of_length_le hPos hW₀ (hn₀.trans hW) hn₀ db,
      pack_eq_of_length_le hPos hW₀ (hd₀.trans hW) hd₀ ((P n).prep db)]
    exact ⟨rfl, rfl⟩
  have hDet : ∀ n < N, ∀ db db', enc n W₀ db = enc n W₀ db' → result n W₀ db = result n W₀ db' := by
    intro n _ db db' h
    have he : pack W₀ db = pack W₀ db' := List.cons.inj h |>.2
    exact congrArg (result n W₀) ((pack_injective hW₀) he)
  have hwork : ∀ n ≥ 2, 1 ≤ work n := by
    intro n hn
    have hLog : 1 ≤ Real.logb 2 n :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr (by rw [Real.rpow_one]; exact_mod_cast hn)
    have hD : (1 : ℝ) ≤ (P n).dlen := by exact_mod_cast commonTwo_dlen_pos n jStar hjStar
    exact one_le_mul_of_one_le_of_one_le hD hLog
  have hspace : ∀ n ≥ 2, 1 ≤ space n := by
    intro n hn
    exact (show 1 ≤ n by omega).trans (Nat.le_add_right _ _)
  let _ : ∀ n, Fintype (Bits n) := fun _ => inferInstance
  have hTail' : ∀ n ≥ N, ∀ W L : ℕ, Kspace * space n ≤ L → n + L ≤ 2 ^ W → ∀ db : Bits n,
      InputFits W (enc n W db) ∧ ∀ (x : Data 160), x.mem = (Data.init (enc n W db) : Data 160).mem →
        ∃ y steps, ExecBoundedExact W L tail x y steps ∧ steps + 1 ≤ ⌊Ktime * work n⌋₊ ∧
          outputList y.mem (y.regs out) = result n W db ∧ y.regs out + (result n W db).length < L := by
    intro n hn W L hSpace hW db
    simpa only [enc, result, space, work, P, mul_assoc] using hTail n hn W L hSpace hW db
  obtain ⟨Ka, Kt, p, hp⟩ := extendFiniteRole_within (N := N) (W₀ := W₀) (Kspace := Kspace)
    (Ktime := Ktime) (addr := 0) (word := 1) out (by decide) tail enc result space work hspace hwork
    (fun _ _ _ => rfl) hStable hDet hTail'
  refine ⟨Kt, Ka, p, ?_⟩
  intro n hn
  simpa only [PrepWithinAddressBound, storedAddressBound, space, work, P, enc, result,
    Nat.cast_add, mul_assoc] using hp n hn

/-- The common representation for both the preprocessed and direct server inputs. -/
def twoServerInput {n : ℕ} (raw : Bool) (P : CommonPreprocessedPIRScheme n 2)
    (b : Fin 2) (W : ℕ) (a : Bits n × Bits (P.qlen b)) : List ℕ :=
  if raw then serverDBInput P.toPreprocessedPIRScheme b W a
  else serverInput P.toPreprocessedPIRScheme b W a

private theorem twoServerInput_eq_prefix {n W : ℕ} (raw : Bool) (P : CommonPreprocessedPIRScheme n 2)
    (b : Fin 2) (a : Bits n × Bits (P.qlen b)) :
    twoServerInput raw P b W a = n :: b.val :: (pack W a.2 ++
      if raw then pack W a.1 else pack W (P.prep a.1)) := by cases raw <;> rfl

private theorem twoServerInput_determines_output {n W : ℕ} (raw : Bool)
    (P : CommonPreprocessedPIRScheme n 2) (hW : 0 < W)
    (b₁ b₂ : Fin 2) (a₁ : Bits n × Bits (P.qlen b₁)) (a₂ : Bits n × Bits (P.qlen b₂))
    (h : twoServerInput raw P b₁ W a₁ = twoServerInput raw P b₂ W a₂) :
    pack W (P.answer b₁ (P.prep a₁.1) a₁.2) = pack W (P.answer b₂ (P.prep a₂.1) a₂.2) := by
  simp only [twoServerInput_eq_prefix, List.cons.injEq, true_and] at h
  have hb := Fin.ext h.1
  subst b₂
  have hlen : (pack W a₁.2).length = (pack W a₂.2).length := by simp only [pack, List.length_ofFn]
  obtain ⟨hq, hd⟩ := List.append_inj h.2 hlen
  have heQ := pack_injective hW hq
  cases raw with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hd
    have heD := pack_injective hW hd
    rw [heD, heQ]
  | true =>
    simp only [ite_true] at hd
    have heD := pack_injective hW hd
    rw [heD, heQ]

set_option maxHeartbeats 800000 in
/-- Both server roles can use the same finite branch construction with their respective
input encodings and scale functions. -/
theorem twoServer_of_tail (raw : Bool) (jStar : ℕ) (hjStar : 1 ≤ jStar)
    {N Kspace : ℕ} {Ktime : ℝ} {r : ℕ} {tail : Code Basis.standard r} (addr word out : Fin r)
    (hne : addr ≠ word) (space : ℕ → ℕ) (work : ℕ → ℝ)
    (hspace : ∀ n ≥ 2, 1 ≤ space n) (hwork : ∀ n ≥ 2, 1 ≤ work n)
    (hTail : ∀ n ≥ N, ∀ W L : ℕ,
      let P := commonTwoScheme n jStar hjStar
      Kspace * space n ≤ L → n + L ≤ 2 ^ W → ∀ (b : Fin 2) (a : Bits n × Bits (P.qlen b)),
        let input := twoServerInput raw P b W a
        let result := pack W (P.answer b (P.prep a.1) a.2)
        InputFits W input ∧ ∀ (x : Data r), x.mem = (Data.init input : Data r).mem →
          ∃ y steps, ExecBoundedExact W L tail x y steps ∧ steps + 1 ≤ ⌊Ktime * work n⌋₊ ∧
            outputList y.mem (y.regs out) = result ∧ y.regs out + result.length < L) :
    ∃ (Kt Ka : ℝ) (p : Program Basis.standard r), ∀ n ≥ 2,
      let P := commonTwoScheme n jStar hjStar
      ∀ b : Fin 2, RunsWithinAddressBound p n ⌊Ka * (space n : ℝ)⌋₊
        (twoServerInput raw P b) (fun W a => pack W (P.answer b (P.prep a.1) a.2)) ⌊Kt * work n⌋₊ := by
  let P (n : ℕ) := commonTwoScheme n jStar hjStar
  let A (n : ℕ) := (b : Fin 2) × (Bits n × Bits ((P n).qlen b))
  let enc (n W : ℕ) (a : A n) := twoServerInput raw (P n) a.1 W a.2
  let result (n W : ℕ) (a : A n) := pack W ((P n).answer a.1 ((P n).prep a.2.1) a.2.2)
  let size (n : ℕ) := max (max n (P n).dlen) (max ((P n).qlen 0) ((P n).alen 0))
  obtain ⟨W₀, hW₀, hFin⟩ := exists_finite_width N size
  have hStable : ∀ n < N, ∀ W ≥ W₀, ∀ a,
      enc n W a = enc n W₀ a ∧ result n W a = result n W₀ a := by
    intro n hn W hW a
    have hPos := hW₀.trans_le hW
    have hn₀ := ((le_max_left n (P n).dlen).trans (le_max_left _ _)).trans (hFin n hn)
    have hd₀ := ((le_max_right n (P n).dlen).trans (le_max_left _ _)).trans (hFin n hn)
    have hQ : (P n).qlen a.1 = (P n).qlen 0 := rfl
    have hA : (P n).alen a.1 = (P n).alen 0 := rfl
    have hq₀ : (P n).qlen a.1 ≤ W₀ := by
      rw [hQ]
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans (hFin n hn)
    have ha₀ : (P n).alen a.1 ≤ W₀ := by
      rw [hA]
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans (hFin n hn)
    dsimp only [enc, result]
    simp only [twoServerInput_eq_prefix,
      pack_eq_of_length_le hPos hW₀ (hn₀.trans hW) hn₀ a.2.1,
      pack_eq_of_length_le hPos hW₀ (hd₀.trans hW) hd₀ ((P n).prep a.2.1),
      pack_eq_of_length_le hPos hW₀ (hq₀.trans hW) hq₀ a.2.2,
      pack_eq_of_length_le hPos hW₀ (ha₀.trans hW) ha₀ ((P n).answer a.1 ((P n).prep a.2.1) a.2.2),
      and_self]
  have hDet : ∀ n < N, ∀ a a', enc n W₀ a = enc n W₀ a' → result n W₀ a = result n W₀ a' :=
    fun n _ a a' h => twoServerInput_determines_output raw (P n) hW₀ a.1 a'.1 a.2 a'.2 h
  let _ : ∀ n, Fintype (A n) := fun _ => Fintype.ofFinite _
  have hHead : ∀ n W a, (enc n W a).head? = some n := by
    intro n W a
    simp [enc, twoServerInput_eq_prefix]
  have hTail' (n : ℕ) (hn : N ≤ n) (W L : ℕ) (hSpace : Kspace * space n ≤ L)
      (hW : n + L ≤ 2 ^ W) (a : A n) := hTail n hn W L hSpace hW a.1 a.2
  obtain ⟨Ka, Kt, p, hp⟩ := extendFiniteRole_within (α := A) (N := N) (W₀ := W₀)
    (Kspace := Kspace) (Ktime := Ktime) addr word out hne tail enc result space work hspace hwork
    hHead hStable hDet hTail'
  refine ⟨Kt, Ka, p, ?_⟩
  intro n hn
  dsimp only
  intro b W hW
  obtain ⟨hf, hr, ha⟩ := hp n hn W hW
  refine ⟨fun a => hf ⟨b, a⟩, ?_, fun a => ha ⟨b, a⟩⟩
  intro a u hu ha
  exact hr ⟨b, a⟩ u hu ha

end DesignPIR.Lib.RTwoTime
