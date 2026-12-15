import DesignPIR.Lib.RAddr.Core
import DesignPIR.Lib.DepirTwo.Intro
import DesignPIR.Lib.TreeMain.Assembly
import DesignPIR.Statements.DepirTime

/-! Resource monotonicity and transportation between the common schemes. -/

namespace DesignPIR.Lib.RMain

open Cslib.WordRAM DesignPIR.WordRAM

theorem storedAddressBound_mono (n dlen : ℕ) {K K' : ℝ} (h : K ≤ K') :
    storedAddressBound n dlen K ≤ storedAddressBound n dlen K' :=
  Nat.floor_le_floor (mul_le_mul_of_nonneg_right h (by positivity))

/-- A direct server uses only the queries and composed answers of the PIR scheme. -/
theorem serverFromDBWithinAddressBound_of_toPIRScheme_eq {n s r B T : ℕ}
    {p : Program Basis.standard r} {P Q : CommonPreprocessedPIRScheme n s}
    (hEq : P.toPIRScheme = Q.toPIRScheme)
    (hP : ServerFromDBWithinAddressBound p P B T) :
    ServerFromDBWithinAddressBound p Q B T := by
  let check (S : PIRScheme n s) : Prop :=
    ∀ b : Fin s, RunsWithinAddressBound p n B
      (fun W (a : Bits n × Bits (S.qlen b)) => [n, b.val] ++ pack W a.2 ++ pack W a.1)
      (fun W a => pack W (S.answer b a.1 a.2)) T
  change check Q.toPIRScheme
  rw [← hEq]
  exact hP

/-- The client input formats are fixed by the seed and answer lengths. The query and
reconstruction programs transfer when their complete PIR schemes agree. -/
theorem clientWithinAddressBound_of_toPIRScheme_eq {n s rQ rR B T : ℕ}
    {pQ : Program Basis.standard rQ} {pR : Program Basis.standard rR}
    {P Q : CommonPreprocessedPIRScheme n s}
    (hEq : P.toPIRScheme = Q.toPIRScheme)
    (hq : ClientQueryWithinAddressBound pQ P B T)
    (hr : ClientReconstructWithinAddressBound pR P B T) :
    ClientQueryWithinAddressBound pQ Q B T ∧
      ClientReconstructWithinAddressBound pR Q B T := by
  obtain ⟨slen, dlen, qlen, alen, prep, query, answer, reconstruct⟩ := P
  obtain ⟨slen', dlen', qlen', alen', prep', query', answer', reconstruct'⟩ := Q
  have hSeed := congrArg Scheme.Seed hEq
  change Bits slen = Bits slen' at hSeed
  have hlen := Fintype.card_congr (Equiv.cast hSeed)
  have hlen' : (2 : ℕ) ^ slen = 2 ^ slen' := by simpa [Bits] using hlen
  obtain rfl : slen = slen' := (Nat.pow_right_inj (by decide : 1 < 2)).1 hlen'
  have hQLen := congrArg Scheme.qlen hEq
  have hALen := congrArg Scheme.alen hEq
  change qlen = qlen' at hQLen
  change alen = alen' at hALen
  subst qlen' alen'
  obtain ⟨_, _, _, _, _, hQuery, _, hReconstruct⟩ := Scheme.mk.inj hEq
  have hquery : query = query' := by
    have h : (fun i ω => ((i, ω), query i ω)) = (fun i ω => ((i, ω), query' i ω)) :=
      eq_of_heq hQuery
    funext i ω
    exact congrArg Prod.snd (congrFun (congrFun h i) ω)
  have hreconstruct : reconstruct = reconstruct' := by
    have h : (fun (st : Fin n × Bits slen) x => reconstruct st.1 st.2 x) =
      (fun st x => reconstruct' st.1 st.2 x) := eq_of_heq hReconstruct
    funext i ω x
    exact congrFun (congrFun h (i, ω)) x
  subst query' reconstruct'
  exact ⟨hq, hr⟩

end DesignPIR.Lib.RMain
