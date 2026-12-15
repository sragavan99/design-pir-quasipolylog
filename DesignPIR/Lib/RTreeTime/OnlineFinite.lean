import DesignPIR.Lib.RTreeTime.Assembly
import DesignPIR.Lib.RTreeTime.FiniteEncoding
import DesignPIR.Lib.RTreeTime.FiniteProgram
import DesignPIR.Lib.TreeServers.AnswerAssembly
import DesignPIR.Lib.TwoMain.ServerInputs

/-! Extend the admitted online server to the finitely many active sizes below its threshold. -/

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM DesignPIR.WordRAM RamKit RTimingFacts RTwoTime TreeBuild TreeServers

set_option autoImplicit false

/-- One fixed online program for all sufficiently large databases in the active tree range. -/
def ActiveTreeOnlineFor {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) : Prop :=
  ∃ (C Kaddr : ℝ) (r n₀ : ℕ) (p : Program Basis.standard r),
    ∀ n ≥ n₀, ∀ (hn : 2 ≤ n) (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
      (b : Fin (t + 1)),
      let P := TREE n t jStar hn ht hStar hJ
      ServerAtWithinAddressBound p P b (storedAddressBound n P.dlen Kaddr)
        (onlineTreeAllowance C n jStar (serverLeafLevel t b))

private abbrev SmallOnlineSize (t jStar N : ℕ) :=
  {i : Fin N // 2 ≤ i.val ∧ Nat.clog 2 (t + 1) * jStar < firstTreeStage i.val}

private noncomputable def smallOnlineScheme {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (i : SmallOnlineSize t jStar N) : CommonPreprocessedPIRScheme i.val.val (t + 1) :=
  TREE i.val.val t jStar i.property.1 ht hStar i.property.2

private abbrev OnlineInput {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (b : Fin s) :=
  Bits n × Bits (P.qlen b)

private abbrev SmallOnlineInput {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :=
  Σ i : SmallOnlineSize t jStar N, Σ b : Fin (t + 1), OnlineInput (smallOnlineScheme ht hStar i) b

private def onlineInput {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (b : Fin s) (W : ℕ)
    (a : OnlineInput P b) : List ℕ :=
  serverInput P.toPreprocessedPIRScheme b W a

private def onlineOutput {n s : ℕ} (P : CommonPreprocessedPIRScheme n s) (b : Fin s) (W : ℕ)
    (a : OnlineInput P b) : List ℕ :=
  pack W (P.answer b (P.prep a.1) a.2)

private theorem online_input_congr {n s W : ℕ} {P : CommonPreprocessedPIRScheme n s} {b : Fin s}
    (hW : 0 < W) {a a' : OnlineInput P b}
    (hEq : onlineInput P b W a = onlineInput P b W a') :
    onlineOutput P b W a = onlineOutput P b W a' := by
  let xs := pack W a.2
  let ys := pack W (P.prep a.1)
  let xs' := pack W a'.2
  let ys' := pack W (P.prep a'.1)
  have he : xs ++ ys = xs' ++ ys' := (List.cons.inj (List.cons.inj hEq).2).2
  have hlen : xs.length = xs'.length := by simp only [xs, xs', length_pack hW]
  obtain ⟨hq, hd⟩ := List.append_inj he hlen
  have hq' : a.2 = a'.2 := pack_injective hW hq
  have hd' : P.prep a.1 = P.prep a'.1 := pack_injective hW hd
  rw [onlineOutput, onlineOutput, hq', hd']

private noncomputable def smallOnlineWidth {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (N : ℕ) : ℕ := by
  classical
  exact max 1 (Finset.univ.sup fun ib : SmallOnlineSize t jStar N × Fin (t + 1) =>
    let P := smallOnlineScheme ht hStar ib.1
    max (P.qlen ib.2) (max P.dlen (P.alen ib.2)))

private theorem small_online_width {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (i : SmallOnlineSize t jStar N) (b : Fin (t + 1)) :
    let V := smallOnlineWidth ht hStar N
    let P := smallOnlineScheme ht hStar i
    P.qlen b ≤ V ∧ P.dlen ≤ V ∧ P.alen b ≤ V := by
  classical
  let f (ib : SmallOnlineSize t jStar N × Fin (t + 1)) :=
    let P := smallOnlineScheme ht hStar ib.1
    max (P.qlen ib.2) (max P.dlen (P.alen ib.2))
  have h := (Finset.le_sup (f := f) (Finset.mem_univ (i, b))).trans
    (le_max_right 1 (Finset.univ.sup f))
  exact ⟨(le_max_left ..).trans h, ((le_max_left ..).trans (le_max_right ..)).trans h,
    ((le_max_right ..).trans (le_max_right ..)).trans h⟩

private theorem small_online_width_pos {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) :
    0 < smallOnlineWidth ht hStar N := (by decide : 0 < 1).trans_le (le_max_left ..)

private noncomputable def smallOnlineKey {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (a : SmallOnlineInput (N := N) ht hStar) : List ℕ :=
  onlineInput (smallOnlineScheme ht hStar a.1) a.2.1 (smallOnlineWidth ht hStar N) a.2.2

private noncomputable def smallOnlineValue {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (a : SmallOnlineInput (N := N) ht hStar) : List ℕ :=
  onlineOutput (smallOnlineScheme ht hStar a.1) a.2.1 (smallOnlineWidth ht hStar N) a.2.2

private noncomputable def smallOnlineRows {t jStar : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar) (N : ℕ) :
    List (List ℕ × List ℕ) := by
  classical
  exact rowsOfFinite (smallOnlineKey (N := N) ht hStar) (smallOnlineValue ht hStar)

private theorem small_online_key_congr {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (a a' : SmallOnlineInput (N := N) ht hStar)
    (he : smallOnlineKey ht hStar a = smallOnlineKey ht hStar a') :
    smallOnlineValue ht hStar a = smallOnlineValue ht hStar a' := by
  obtain ⟨i, b, a⟩ := a
  obtain ⟨i', b', a'⟩ := a'
  have hi : i = i' := Subtype.ext (Fin.ext (congrArg (fun xs : List ℕ => xs.getD 0 0) he))
  subst i'
  have hb : b = b' := Fin.ext (congrArg (fun xs : List ℕ => xs.getD 1 0) he)
  subst b'
  exact online_input_congr (small_online_width_pos ht hStar) he

private theorem small_online_find {t jStar N : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (a : SmallOnlineInput (N := N) ht hStar) :
    ((smallOnlineRows ht hStar N).find? (fun row => row.1 == smallOnlineKey ht hStar a)).map Prod.snd =
      some (smallOnlineValue ht hStar a) := by
  classical
  exact find_rowsOfFinite (small_online_key_congr ht hStar) a

private theorem small_online_at_width {t jStar N W : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hW : smallOnlineWidth ht hStar N ≤ W) (a : SmallOnlineInput (N := N) ht hStar) :
    let P := smallOnlineScheme ht hStar a.1
    smallOnlineKey ht hStar a = onlineInput P a.2.1 W a.2.2 ∧
      smallOnlineValue ht hStar a = onlineOutput P a.2.1 W a.2.2 := by
  let V := smallOnlineWidth ht hStar N
  have hv : 0 < V := small_online_width_pos ht hStar
  obtain ⟨hQ, hD, hA⟩ := small_online_width ht hStar a.1 a.2.1
  have he {d : ℕ} (hd : d ≤ V) (x : Bits d) : pack V x = pack W x :=
    pack_eq_of_length_le hv (hv.trans_le hW) hd (hd.trans hW) x
  constructor
  · let P := smallOnlineScheme ht hStar a.1
    let b := a.2.1
    let input := a.2.2
    change [a.1.val.val, b.val] ++ pack V input.2 ++ pack V (P.prep input.1) =
      [a.1.val.val, b.val] ++ pack W input.2 ++ pack W (P.prep input.1)
    rw [he hQ, he hD]
  · unfold smallOnlineValue onlineOutput
    rw [he hA]

private theorem small_online_row_fits {t jStar N W B : ℕ} (ht : 2 ≤ t) (hStar : 1 ≤ jStar)
    (hW : smallOnlineWidth ht hStar N ≤ W) (hB : B ≤ 2 ^ W)
    (hKey : 2 * smallOnlineWidth ht hStar N + 2 < B) (hServer : t < B) (hN : N ≤ B)
    {row : List ℕ × List ℕ} (hr : row ∈ smallOnlineRows ht hStar N) :
    row.1.length < B ∧ row.2.length < B ∧
      (∀ v ∈ row.1, Fits W v) ∧ (∀ v ∈ row.2, Fits W v) := by
  classical
  obtain ⟨a, rfl⟩ := mem_rowsOfFinite.mp hr
  obtain ⟨hIn, hOut⟩ := small_online_at_width ht hStar hW a
  rw [hIn, hOut]
  let P := smallOnlineScheme ht hStar a.1
  let i := a.1.val.val
  let b := a.2.1
  let data := a.2.2
  have hw : 0 < W := (small_online_width_pos ht hStar).trans_le hW
  obtain ⟨hQ, hD, hA⟩ := small_online_width ht hStar a.1 b
  have hi : Fits W i := (a.1.val.isLt.trans_le hN).trans_le hB
  have hb : Fits W b.val := ((Nat.le_of_lt_succ b.isLt).trans_lt hServer).trans_le hB
  change P.qlen b ≤ smallOnlineWidth ht hStar N at hQ
  change P.dlen ≤ smallOnlineWidth ht hStar N at hD
  change P.alen b ≤ smallOnlineWidth ht hStar N at hA
  have hLen : P.qlen b + P.dlen + 2 < B := by omega
  have hInput : InputFits W (onlineInput P b W data) :=
    TwoMain.server_input_fits P.toPreprocessedPIRScheme b hw hi hb (hLen.trans_le hB) data
  have hLength : (onlineInput P b W data).length < B := by
    change ([i, b.val] ++ pack W data.2 ++ pack W (P.prep data.1)).length < B
    simp only [List.length_append, List.length_cons, List.length_nil]
    have hq := length_pack_le hw data.2
    have hd := length_pack_le hw (P.prep data.1)
    change (pack W data.2).length ≤ P.qlen b at hq
    change (pack W (P.prep data.1)).length ≤ P.dlen at hd
    omega
  refine ⟨hLength, ?_, hInput.2, fun v hv => pack_fits _ hv⟩
  exact (length_pack_le hw _).trans_lt (hA.trans_lt (by omega))

private theorem online_allowance_add {n jStar level m : ℕ} {C : ℝ}
    (hJ : 1 ≤ firstTreeStage n) :
    onlineTreeAllowance C n jStar level + m ≤
      onlineTreeAllowance (max C 0 + (m : ℝ)) n jStar level := by
  let P := (firstTreeStage n : ℝ) ^ (2 * level + 3)
  let c := ((depirLevelBounds (firstTreeStage n) jStar (level + 1)).componentCount : ℝ)
  let E := c * (2 : ℝ) ^ (max C 0 * P)
  have hP : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hJ)
  have hc : 1 ≤ c := by
    unfold c
    exact_mod_cast ((Nat.one_le_two_pow (n := TreeServers.componentBits
      (firstTreeStage n) jStar (level + 1))).trans_eq (TreeServers.component_count_eq_two_pow ..).symm)
  have hExp : 1 ≤ (2 : ℝ) ^ (max C 0 * P) :=
    Real.one_le_rpow one_le_two (mul_nonneg (le_max_right ..) (zero_le_one.trans hP))
  have hE : 1 ≤ E := by dsimp only [E]; exact one_le_mul_of_one_le_of_one_le hc hExp
  have hM : (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((m : ℝ) * P) := by
    calc
      _ ≤ (2 : ℝ) ^ (m : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast (Nat.lt_two_pow_self (n := m) : m + 1 ≤ 2 ^ m)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two
        (le_mul_of_one_le_right (Nat.cast_nonneg m) hP)
  have hOld : c * (2 : ℝ) ^ (C * P) ≤ E :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_one.trans hP))) (zero_le_one.trans hc)
  unfold onlineTreeAllowance
  apply Nat.le_floor
  push_cast
  change (⌊c * (2 : ℝ) ^ (C * P)⌋₊ : ℝ) + m ≤ c * (2 : ℝ) ^ ((max C 0 + m) * P)
  calc
    _ ≤ E + m := by
      have hFloor := (Nat.floor_le (by positivity)).trans hOld
      linarith only [hFloor]
    _ ≤ E * ((m : ℝ) + 1) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hE) (Nat.cast_nonneg (α := ℝ) m)]
    _ ≤ E * (2 : ℝ) ^ ((m : ℝ) * P) := mul_le_mul_of_nonneg_left hM (zero_le_one.trans hE)
    _ = _ := by unfold E; rw [add_mul, Real.rpow_add (by norm_num : 0 < (2 : ℝ)), mul_assoc]

private theorem stored_address_nat (n dlen K : ℕ) :
    storedAddressBound n dlen (K : ℝ) = K * (n + dlen) := by
  rw [storedAddressBound, ← Nat.cast_add, ← Nat.cast_mul, Nat.floor_natCast]

/-- The finite guard handles active sizes below the numerical cutoff using the same TREE scheme
and the same packed input and output as the uniform leaf algorithm. -/
theorem tree_online_programs_of_active {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε)
    (hActive : ActiveTreeOnlineFor ht (leastStage_pos t ε hε)) : TreeOnlinePrograms ht hε := by
  classical
  let jStar := leastStage t ε hε
  let hStar := leastStage_pos t ε hε
  obtain ⟨C, K, r, N, p, hp⟩ := hActive
  let V := smallOnlineWidth ht hStar N
  let cap := 4 + 2 * V + t + N + 2 ^ V + 2 ^ N
  let Kaddr := max K (cap : ℝ)
  let rows := smallOnlineRows ht hStar N
  let mask := finiteSizeMask N (fun _ => True)
  let m := finiteRowsSteps rows + 8
  refine ⟨max C 0 + (m : ℝ), Kaddr, r + 2, withFiniteRows mask rows p, ?_⟩
  intro n hn hRange P b ℓ hDepth
  let B := storedAddressBound n P.dlen Kaddr
  let Told := onlineTreeAllowance C n jStar (serverLeafLevel t b)
  let T := max Told (finiteRowsSteps rows + 1)
  have hLevel : serverLeafLevel t b = ℓ.val := by simp [serverLeafLevel, hDepth]
  have hStage : 1 ≤ firstTreeStage n := by have := hRange.1; omega
  have hCap : cap ≤ B := by
    have h := storedAddressBound_mono (n := n) (d := P.dlen) (le_max_right K (cap : ℝ))
    rw [stored_address_nat] at h
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans h
  have hCap' : 4 + 2 * V + t + N + 2 ^ V + 2 ^ N ≤ B := hCap
  have hVpow : 0 < 2 ^ V := Nat.two_pow_pos _
  have hNpow : 0 < 2 ^ N := Nat.two_pow_pos _
  have hB : 1 < B := by omega
  have hMask : mask < n + B :=
    (finite_size_mask_lt N (fun _ => True)).trans_le (by omega)
  have hSmall (hset : wordBit mask n = 1) : n < N :=
    ((word_bit_finite_size_mask N n (fun _ => True)).1 hset).1
  have hLarge (hzero : wordBit mask n ≠ 1) : N ≤ n := by
    by_contra! hN
    exact hzero ((word_bit_finite_size_mask N n (fun _ => True)).2 ⟨hN, trivial⟩)
  have hRun : RunsWithinAddressBound (withFiniteRows mask rows p) n B
      (fun W a => onlineInput P b W a) (fun W a => onlineOutput P b W a) (T + 7) := by
    apply runsWithinAddressBound_withFiniteRows hn hB hMask
    · intro W a
      simp [onlineInput, serverInput, Data.init_mem_succ]
    · intro hset W hW a
      have hVW : V ≤ W := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have hBW : B ≤ 2 ^ W := by omega
      let i : SmallOnlineSize t jStar N := ⟨⟨n, hSmall hset⟩, hn, hRange.1⟩
      let data : SmallOnlineInput ht hStar := ⟨i, b, a⟩
      have he := small_online_at_width ht hStar hVW data
      change smallOnlineKey ht hStar data = onlineInput P b W a ∧
        smallOnlineValue ht hStar data = onlineOutput P b W a at he
      have hRows := fun row hr => small_online_row_fits ht hStar hVW hBW
        (by omega : 2 * V + 2 < B) (by omega : t < B) (by omega : N ≤ B) (row := row) hr
      have hOne := hRows (smallOnlineKey ht hStar data, smallOnlineValue ht hStar data)
        (mem_rowsOfFinite.mpr ⟨data, rfl⟩)
      refine ⟨⟨?_, ?_⟩, ?_, hRows⟩
      · rw [← he.1]
        exact hOne.1.trans_le hBW
      · rw [← he.1]
        exact hOne.2.2.1
      · rw [← he.1, ← he.2]
        exact small_online_find ht hStar data
    · intro _
      exact le_max_right ..
    · intro hzero
      exact RAddr.runsWithinAddressBound_mono (hp n (hLarge hzero) hn hRange.1 b)
        (storedAddressBound_mono (le_max_left ..)) (le_max_left ..)
  change RunsWithinAddressBound _ n B (fun W a => onlineInput P b W a)
    (fun W a => onlineOutput P b W a) (onlineTreeAllowance (max C 0 + (m : ℝ)) n jStar ℓ.val)
  rw [← hLevel]
  refine RAddr.runsWithinAddressBound_mono hRun le_rfl ?_
  refine (show T + 7 ≤ Told + m by dsimp only [T, m]; omega).trans (online_allowance_add hStage)

end DesignPIR.Lib.RTreeTime
