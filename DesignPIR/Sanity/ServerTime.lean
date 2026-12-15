import DesignPIR.Proofs.lem_stage_level_data
import DesignPIR.Proofs.thm_stages
import DesignPIR.Sanity.WordRAM
import DesignPIR.Statements.ServerTime

/-! # Checks for server time and address bounds -/

namespace DesignPIR.Sanity

open Cslib.WordRAM DesignPIR.WordRAM DesignPIR.WordRAM.Sanity

/-- A correct and private four-bit scheme with a timed preprocessing program and a timed
direct server. The server's time allowance is five steps and its address bound is three. -/
example :
    let P := dlScheme 4
    P.toPIRScheme.Correct (pirTask 4) ∧ P.toPIRScheme.TPrivate 1 ∧
    PrepWithin sliceProg 2 P 5 ∧
    ServerFromDBWithin sliceProg 2 P ⌊(5 / 16 : ℝ) * (4 : ℝ) ^ (1 + 1 : ℝ)⌋₊ ⌊(3 / 4 : ℝ) * 4⌋₊ := by
  have ht : ⌊(5 / 16 : ℝ) * (4 : ℝ) ^ (1 + 1 : ℝ)⌋₊ = 5 := by norm_num
  have ha : ⌊(3 / 4 : ℝ) * 4⌋₊ = 3 := by norm_num
  dsimp only
  rw [ht, ha]
  exact ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, dlScheme_prepWithin 4, dlScheme_serverFromDBWithin 4⟩

/-- The direct server cannot meet a time allowance below five or an address bound below three.
Its execution on the zero database takes five steps and includes a store at address two. -/
theorem sliceProg_bounds {T A : ℕ} (h : ServerFromDBWithin sliceProg 2 (dlScheme 4) T A) :
    5 ≤ T ∧ 3 ≤ A := by
  let a : Bits 4 × Bits 0 := (0, 0)
  have hW : logWidth 2 4 ≤ 6 := by decide
  have hin : serverDBInput (dlScheme 4) 0 6 a = [4, 0, 0] := by decide
  obtain ⟨hfit, m, hrun, htime⟩ := runsWithin_iff.1 (h 0).1 a 6 hW
  have haddr := (h 0).2 a 6 hW hfit
  rw [hin] at hfit hrun haddr
  have hsteps := (executesList_unique (sliceProg_executes (by decide : 2 ≤ 6) hfit) hrun).2
  refine ⟨hsteps ▸ htime, ?_⟩
  let d₀ : Data 2 := .init [4, 0, 0]
  let d₁ := d₀.set 0 3
  let d₂ := d₁.set 1 2
  let d₃ := d₂.set 0 1
  have hprefix : Runs 6 sliceProg (.init [4, 0, 0]) ⟨3, d₃⟩ 3 := by
    refine .head _ ⟨1, d₁⟩ _ _ ?_ (.head _ ⟨2, d₂⟩ _ _ ?_ (.single ?_))
    · exact step_op (p := sliceProg) (s := ⟨0, d₀⟩) (o := .load 0 0) rfl rfl
    · exact step_op (p := sliceProg) (s := ⟨1, d₁⟩) (o := .const 1 2) rfl
        (Data.put_of_fits (by decide : Fits 6 2))
    · exact step_op (p := sliceProg) (s := ⟨2, d₂⟩) (o := Op.bin .sub 0 0 1) rfl
        (Data.put_of_fits (by decide : Fits 6 1))
  exact (haddr ⟨3, d₃⟩ 3 hprefix).2 1 0 rfl

example : ¬ ServerFromDBWithin sliceProg 2 (dlScheme 4) 4 3 := fun h => by
  have := (sliceProg_bounds h).1
  omega

example : ¬ ServerFromDBWithin sliceProg 2 (dlScheme 4) 5 2 := fun h => by
  have := (sliceProg_bounds h).2
  omega

private def commonIdentity : CommonPreprocessedPIRScheme 4 2 where
  slen := 0
  dlen := 4
  qlen _ := 0
  alen _ := 4
  prep := id
  query _ _ _ := 0
  answer _ stored _ := stored
  reconstruct i _ ans := ans 0 i

private theorem sliceProg_step_ne_halt {W pc : ℕ} {d : Data 2} {o : Op Basis.standard 2}
    (hp : sliceProg[pc]? = some (.op o)) (v : ℕ) : step W sliceProg ⟨pc, d⟩ ≠ .halt v := by
  simp only [step, hp]
  split <;> simp

/-- `sliceProg` returns at address `2` a list no longer than its input. -/
private theorem sliceProg_returnsBelow (W : ℕ) (input : List ℕ) :
    ReturnsBelow W sliceProg input (input.length + 3) := by
  have inv : ∀ t m, Runs W sliceProg (.init input) t m →
      (t.pc ≤ 3 → t.data.mem = (Data.init input : Data 2).mem) ∧
      (t.pc = 0 → t.data.regs 0 = 0) ∧
      (1 ≤ t.pc → t.pc ≤ 3 → t.data.regs 0 ≤ input.length) ∧
      (2 ≤ t.pc → t.pc ≤ 3 → t.data.regs 1 = 2) ∧
      (t.pc = 4 → t.data.regs 1 = 2 ∧ t.data.mem 2 ≤ input.length) := by
    intro t m h
    induction h with
    | refl => simp [State.init, Data.init]
    | tail b c k _ h2 ih =>
      rcases b with ⟨pc, d⟩
      obtain ⟨ihm, ih0, ih1, ih2, -⟩ := ih
      simp only [Next] at h2
      rcases pc with _ | _ | _ | _ | _ | pc
      · simp [step, sliceProg] at h2
        subst h2
        have hm := ihm (by simp)
        have h0 := ih0 rfl
        simp only at hm h0
        simp [hm, h0, Data.init_mem_zero]
      · by_cases hf : Fits W 2 <;> simp [step, sliceProg, Data.put, hf] at h2
        subst h2
        have hm := ihm (by simp)
        have h0 := ih1 (by simp) (by simp)
        simp only at hm h0
        simp [hm, h0]
      · by_cases hf : Fits W (d.regs 0 - d.regs 1) <;>
          simp [step, sliceProg, Data.put, hf] at h2
        subst h2
        have hm := ihm (by simp)
        have h0 := ih1 (by simp) (by simp)
        have h1 := ih2 (by simp) (by simp)
        simp only at hm h0 h1
        simp [hm, h1]
        omega
      · simp [step, sliceProg] at h2
        subst h2
        have h0 := ih1 (by simp) (by simp)
        have h1 := ih2 (by simp) (by simp)
        simp only at h0 h1
        simp [h1, h0]
      · simp [step, sliceProg] at h2
      · simp [step, sliceProg] at h2
  intro t m v hr hh
  obtain ⟨-, -, -, -, h4⟩ := inv t m hr
  rcases t with ⟨pc, d⟩
  rcases pc with _ | _ | _ | _ | _ | pc
  · exact absurd hh (sliceProg_step_ne_halt rfl v)
  · exact absurd hh (sliceProg_step_ne_halt rfl v)
  · exact absurd hh (sliceProg_step_ne_halt rfl v)
  · exact absurd hh (sliceProg_step_ne_halt rfl v)
  · obtain ⟨h1, hm⟩ := h4 rfl
    simp only at h1 hm
    simp [step, sliceProg, h1] at hh
    subst hh
    simp only [length_outputList]
    omega
  · simp [step, sliceProg] at hh

/-- An address-bounded direct server on a common-preprocessing scheme. -/
example : ServerFromDBWithinAddressBound sliceProg commonIdentity 60 5 := by
  intro b W hW
  have hWidth : logWidth 2 4 ≤ W := by
    change 6 ≤ W
    by_contra! hSmall
    have hPower := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show W ≤ 5 by omega)
    omega
  have hTime := ((dlScheme_serverFromDBWithin 4) b).1 W hWidth
  refine ⟨hTime.1, hTime.2, fun a => ⟨fun t m hRun => ?_, fun t m v hr hh => ?_⟩⟩
  · obtain ⟨hLoad, hStore⟩ := sliceProg_addressesBelow W
      (serverDBInput commonIdentity.toPreprocessedPIRScheme b W a) t m hRun
    exact ⟨fun d x h => (hLoad d x h).trans (by decide),
      fun x v h => (hStore x v h).trans (by decide)⟩
  · have hW6 : 6 ≤ W := hWidth
    have hq : (0 + W - 1) / W < 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hx : (4 + W - 1) / W < 2 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hlen : (serverDBInput commonIdentity.toPreprocessedPIRScheme b W a).length ≤ 57 := by
      simp only [serverDBInput, WordRAM.pack, List.length_append, List.length_ofFn,
        List.length_cons, List.length_nil]
      change 2 + (0 + W - 1) / W + (4 + W - 1) / W ≤ 57
      omega
    have := sliceProg_returnsBelow W _ t m v hr hh
    omega


/-! ## The stages and layouts of the server statements -/

/-- At `ε = 1` the least two-server truncation stage of `lem:depir-two-time` is `14`. -/
example : IsLeast {j : ℕ | 1 ≤ j ∧
    (truncationConstant j : ℝ) + 2 * j + 3 ≤ (1 : ℝ) * 2 ^ j} 14 := by
  refine ⟨⟨by norm_num, by norm_num [truncationConstant]⟩, ?_⟩
  rintro j ⟨h1, h2⟩
  by_contra hlt
  push Not at hlt
  interval_cases j <;> norm_num [truncationConstant] at h2

/-- At `t = 2` (`r = 2`) and `ε = 1` the least tree truncation stage of `lem:depir-t-time` is
`18`. -/
example : IsLeast {j : ℕ | 1 ≤ j ∧
    ((Nat.clog 2 (2 + 1) : ℕ) : ℝ) * ((truncationConstant j : ℝ) +
      2 ^ (Nat.clog 2 (2 + 1)) * (2 * j + 3)) ≤ min 1 (1 : ℝ) / 8 * 2 ^ j} 18 := by
  have hr : Nat.clog 2 (2 + 1) = 2 := by decide
  rw [hr]
  refine ⟨⟨by norm_num, by norm_num [truncationConstant]⟩, ?_⟩
  rintro j ⟨h1, h2⟩
  by_contra hlt
  push Not at hlt
  interval_cases j <;> norm_num [truncationConstant] at h2

/-- At `t = 2` and `jStar = 18`, condition (iii) of `lem:depir-t-time`, `c₀ J^(2r+1) ≤ J^(3r)`,
reads `c₀ ≤ J` with `c₀ = 3 + 4 · 2^38`. -/
example :
    let r := 2; let jStar := 18
    r + 1 + (r + 2) * 2 ^ ((jStar + 1) * r) = 3 + 4 * 2 ^ 38 := by
  decide

/-- The ordinary size and height bounds allow a split into one and four leaves.
The timed convention splits five leaves into three and two. -/
example :
    let other : ServerTree := .node () .nil (.node () (.node () .nil .nil) (.node () .nil .nil))
    other.numLeaves = 5 ∧ other.height ≤ Nat.clog 2 5 ∧ other ≠ timingBalancedTree 5 := by
  dsimp only
  refine ⟨by decide, by decide, ?_⟩
  norm_num [timingBalancedTree]

/-- A depth-one leaf has the padded two-server table length. -/
example (J jStar : ℕ) : timingTreeLeafStorage J jStar 0 =
    tabulationPairBound J jStar 2 * 2 ^ (truncationBlocks J jStar * summaryLength jStar 2) := by
  simp [timingTreeLeafStorage, depirLevelBounds]

open DesignPIR.Statements

/-- In the tree range of the running-time result, one preprocessing run prepares the
sum of the leaves' table lengths. -/
example : lem_depir_t_time → ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (Kprep Kaddr : ℝ) (rP : ℕ) (pP : Program Basis.standard rP) (n₀ : ℕ), 2 ≤ n₀ ∧
      ∀ n ≥ n₀, ∃ (P : CommonPreprocessedPIRScheme n (t + 1)) (L : LeafTableLayout n (t + 1)),
        P.FollowsCanonicalTree L ε ∧
        PrepWithinAddressBound pP P (storedAddressBound n L.storageLength Kaddr)
          ⌊Kprep * (L.storageLength : ℝ) * Real.logb 2 n⌋₊ := by
  rintro ⟨_, hK⟩ t ht ε hε
  obtain ⟨_, _, _, Kprep, Kaddr, _, rP, _, n₀, _, pP, _, _, _, hN, hn⟩ := hK t ht ε hε
  refine ⟨Kprep, Kaddr, rP, pP, n₀, hN, fun n hn' => ?_⟩
  obtain ⟨hRange, hAt⟩ := hn n (hN.trans hn')
  obtain ⟨P, L, hStored, _, _, hCanonical, hprep, _⟩ := hAt (hRange hn')
  exact ⟨P, L, hCanonical, by simpa only [hStored] using hprep⟩

/-- The stage designs supply an admissible family for every tolerance. -/
private theorem timingFallbackFamily_exists (t : ℕ) (ht : 2 ≤ t) :
    ∃ fallback : TimingFallbackFamily t, ∀ ε : ℝ, fallback.Admissible ε := by
  have hStage (j : ℕ) : ∃ G, IsStageDesign j G := (DesignPIR.thm_stages j).1
  let G (j : ℕ) := Classical.choose (hStage j)
  have hG (j : ℕ) : IsStageDesign j (G j) := Classical.choose_spec (hStage j)
  let fallback : TimingFallbackFamily t := fun n ℓ => G (firstTreeStage n + 10 * ℓ.val)
  refine ⟨fallback, fun _ _ _ n hn _ => ⟨fun ℓ => hG _, ?_⟩⟩
  exact (DesignPIR.lem_stage_level_data n t hn (by omega) (fallback n) (fun ℓ => hG _)).1

/-- The preprocessing and direct-server statements can use the same supplied family
at every length in their many-server clauses. -/
example (hPrep : lem_preprocess_time) (hDirect : lem_depir_no_prep_t_time)
    (t : ℕ) (ht : 2 ≤ t) (ε : ℝ) (hε : 0 < ε)
    (fallback : TimingFallbackFamily t) (hFallback : fallback.Admissible ε) :
    ∀ n ≥ 2, ∃ (Pprep Pdirect : CommonPreprocessedPIRScheme n (t + 1))
      (Lprep Ldirect : LeafTableLayout n (t + 1)),
      Pprep.FollowsTimedDepirTree Lprep ε (fallback n) ∧
      Pdirect.FollowsTimedDepirTree Ldirect ε (fallback n) := by
  obtain ⟨_, _, hPrep⟩ := hPrep
  obtain ⟨_, _, hDirect⟩ := hDirect
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPrepFamily⟩ := hPrep t ht ε hε
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hDirectFamily⟩ := hDirect t ht ε hε
  obtain ⟨_, _, _, _, hPrepAt⟩ := hPrepFamily fallback hFallback
  obtain ⟨_, _, _, _, _, _, hDirectAt⟩ := hDirectFamily fallback hFallback
  intro n hn
  obtain ⟨Pprep, Lprep, hPrepFollows, _⟩ := hPrepAt n hn
  obtain ⟨Pdirect, Ldirect, hDirectFollows, _⟩ := hDirectAt n hn
  exact ⟨Pprep, Pdirect, Lprep, Ldirect, hPrepFollows, hDirectFollows⟩

/-- The many-server preprocessing statement also supplies a single computation
on the complete common layout at the small lengths. -/
example : lem_preprocess_time → ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ (Kprep Kaddr : ℝ) (rP : ℕ) (pP : Program Basis.standard rP), ∀ n ≥ 2,
      ∃ (P : CommonPreprocessedPIRScheme n (t + 1)),
        PrepWithinAddressBound pP P (storedAddressBound n P.dlen Kaddr)
          ⌊Kprep * (P.dlen : ℝ) * Real.logb 2 n⌋₊ := by
  rintro ⟨_, _, hK⟩ t ht ε hε
  obtain ⟨fallback, hFallback⟩ := timingFallbackFamily_exists t ht
  obtain ⟨_, _, _, _, Kprep, Kaddr, _, _, _, _, _, _, hFamily⟩ := hK t ht ε hε
  obtain ⟨rP, _, pP, _, hAt⟩ := hFamily fallback (hFallback ε)
  refine ⟨Kprep, Kaddr, rP, pP, fun n hn => ?_⟩
  obtain ⟨P, _, _, _, _, _, hprep, _⟩ := hAt n hn
  exact ⟨P, hprep⟩

/-- The no-preprocessing time result keeps the two-server specialization and the
linear address allowance on the direct input in the many-server branch. -/
example : lem_depir_no_prep_t_time →
    lem_depir_no_prep_time ∧ ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ (Ktime Kaddr : ℝ) (rS : ℕ) (pS : Program Basis.standard rS), ∀ n ≥ 2,
        ∃ P : CommonPreprocessedPIRScheme n (t + 1),
          ServerFromDBWithinAddressBound pS P ⌊Kaddr * (n : ℝ)⌋₊
            ⌊Ktime * (n : ℝ) ^ (1 + ε)⌋₊ := by
  rintro ⟨hTwo, _, hK⟩
  refine ⟨hTwo, fun t ht ε hε => ?_⟩
  obtain ⟨fallback, hFallback⟩ := timingFallbackFamily_exists t ht
  obtain ⟨_, _, _, _, Ktime, Kaddr, _, _, _, _, _, _, _, _, hFamily⟩ := hK t ht ε hε
  obtain ⟨rS, _, _, pS, _, _, hAt⟩ := hFamily fallback (hFallback ε)
  refine ⟨Ktime, Kaddr, rS, pS, fun n hn => ?_⟩
  obtain ⟨P, _, _, _, _, _, hServer, _, _⟩ := hAt n hn
  exact ⟨P, hServer⟩

end DesignPIR.Sanity
