import DesignPIR.Lib.RamKit.PackedLayout
import DesignPIR.Lib.TreeMain.BoundedCalls
import DesignPIR.Lib.TreeServers.LengthBounds
import DesignPIR.Lib.RamKit.Word
import DesignPIR.Lib.TwoClient.Stage

/-! Initialize the exact dimensions and packed input addresses for a fixed leaf. -/

namespace DesignPIR.Lib.TreeServers

open Cslib.WordRAM DesignPIR.WordRAM TreeBuild RamKit Finset

/-- The three frozen server inputs have different second payloads. -/
inductive ServerSetupMode
  | prep
  | online
  | direct

/-- Address of the packed database or stored table. -/
def serverPayloadBase (mode : ServerSetupMode) (W Q : ℕ) : ℕ :=
  match mode with
  | .prep => 3
  | .online | .direct => 3 + packedWordCount W Q

/-- Logical length of the database or stored table. -/
def serverPayloadLength (mode : ServerSetupMode) (n D : ℕ) : ℕ :=
  match mode with
  | .online => D
  | .prep | .direct => n

/-- First word after the packed input, available for the output or scratch. -/
def serverPayloadEnd (mode : ServerSetupMode) (W n Q D : ℕ) : ℕ :=
  serverPayloadBase mode W Q + packedWordCount W (serverPayloadLength mode n D)

private def setupStageBank : Fin 8 → Fin 24 := ![16, 0, 1, 7, 8, 9, 10, 11]
private def setupLengthBank : Fin 16 → Fin 24 := Fin.castAdd 8

private def setupReadHeaderCode : Code Basis.standard 24 :=
  .seq (.op (.const 23 1)) (.op (.load 16 23))

private def setupRootDimensionsCode : Code Basis.standard 24 :=
  .seq (.op (.const 2 1)) (.op (.const 3 0))

private def setupDimensionsCode (jStar : ℕ) : ℕ → Code Basis.standard 16
  | 0 => lengthStepCode jStar 0
  | level + 1 => .seq (setupDimensionsCode jStar level) (lengthStepCode jStar (level + 1))

/-- Total time of the dimension steps through and including the selected parent depth. -/
def serverDimensionTime (J jStar : ℕ) : ℕ → ℕ
  | 0 => lengthStepTime J jStar 0
  | level + 1 => serverDimensionTime J jStar level + lengthStepTime J jStar (level + 1)

private theorem lengthStep_regOnly (jStar level : ℕ) : IsRegOnlyCode (lengthStepCode jStar level) := by
  repeat' constructor

private theorem stage_regOnly : IsRegOnlyCode TwoClient.stageCode := by decide

private theorem setup_dimensions_execBounded {W L J jStar level : ℕ} {x : Data 16}
    (hstage : (level + 1) * jStar ≤ J) (hfitJ : Fits W J)
    (hfits : ∀ i ≤ level, LevelFits W J jStar i)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = lagrangeWidth J) (hA : x.regs 2 = 1)
    (hC : x.regs 3 = 0) :
    ∃ y, ExecBounded W L (setupDimensionsCode jStar level) x y (serverDimensionTime J jStar level) ∧
      y.regs 0 = J ∧ y.regs 1 = targetLength J jStar (level + 1) ∧
      y.regs 2 = outputCount J jStar (level + 1) ∧ y.regs 3 = componentBits J jStar (level + 1) ∧
      y.regs 6 = 2 ^ storageBits J jStar level ∧ y.mem = x.mem := by
  induction level with
  | zero =>
    obtain ⟨d, caps, q, a, out⟩ := hfits 0 le_rfl
    obtain ⟨y, hy, h₀, h₁, h₂, h₃, _, _, h₆, hm⟩ :=
      length_step_code_exec hstage hJ hN hA hC hfitJ d caps q a out
    exact ⟨y, ExecBounded.of_execWithin_regOnly (lengthStep_regOnly jStar 0) hy,
      h₀, h₁, h₂, h₃, h₆, hm⟩
  | succ level ih =>
    have hprev : (level + 1) * jStar ≤ J :=
      (Nat.mul_le_mul_right jStar (Nat.le_succ _)).trans hstage
    obtain ⟨z, hz, hzJ, hzN, hzA, hzC, _, hzm⟩ := ih hprev
      (fun i hi => hfits i (hi.trans (Nat.le_succ _)))
    obtain ⟨d, caps, q, a, out⟩ := hfits (level + 1) le_rfl
    obtain ⟨y, hy, h₀, h₁, h₂, h₃, _, _, h₆, hm⟩ :=
      length_step_code_exec hstage hzJ hzN hzA hzC hfitJ d caps q a out
    exact ⟨y, hz.seq (ExecBounded.of_execWithin_regOnly (lengthStep_regOnly jStar _) hy),
      h₀, h₁, h₂, h₃, h₆, hm.trans hzm⟩

private def setupComponentCountCode : Code Basis.standard 24 :=
  .seq (.op (.const 4 1)) (.op (.bin .shiftLeft 4 4 3))

private def setupPayloadInitCode (mode : ServerSetupMode) : Code Basis.standard 24 :=
  .seq (.op (.const 17 3)) (.op (.copy 19 (match mode with | .online => 6 | _ => 16)))

private def packedEndCore : Code Basis.standard 6 :=
  .seq (packedWordCountCode 0 2 3 4 5) (.op (.bin .add 0 1 0))

private def queryEndBank : Fin 6 → Fin 24 := ![18, 17, 1, 21, 22, 23]
private def payloadEndBank : Fin 6 → Fin 24 := ![20, 18, 19, 21, 22, 23]

private def setupPayloadBaseCode (mode : ServerSetupMode) : Code Basis.standard 24 :=
  match mode with
  | .prep => .op (.copy 18 17)
  | .online | .direct => packedEndCore.rename queryEndBank

/-- Compute the dimensions and bases for a leaf of statically selected parent depth.
Final registers are `0` stage, `1` query length, `2` answer length, `3` component bits,
`4` component count, `6` stored length, `16` database length, `17` first payload base,
`18` database or table base, `19` database or table length and `20` packed input end. -/
def serverSetupCode (mode : ServerSetupMode) (jStar level : ℕ) : Code Basis.standard 24 :=
  .seq setupReadHeaderCode <|
  .seq (TwoClient.stageCode.rename setupStageBank) <|
  .seq setupRootDimensionsCode <|
  .seq ((setupDimensionsCode jStar level).rename setupLengthBank) <|
  .seq setupComponentCountCode <|
  .seq (setupPayloadInitCode mode) <|
  .seq (setupPayloadBaseCode mode) (packedEndCore.rename payloadEndBank)

/-- The setup allowance includes two packed word counts when a query is present. -/
def serverSetupTime (n jStar level : ℕ) : ℕ :=
  TwoClient.stageSteps n + serverDimensionTime (firstTreeStage n) jStar level + 28

/-- The leaf dimensions and addresses, with the source memory frame. -/
structure ServerSetupResult (mode : ServerSetupMode) (W n jStar level : ℕ)
    (x y : Data 24) : Prop where
  stage : y.regs 0 = firstTreeStage n
  queryLength : y.regs 1 = targetLength (firstTreeStage n) jStar (level + 1)
  answerLength : y.regs 2 = outputCount (firstTreeStage n) jStar (level + 1)
  componentWidth : y.regs 3 = componentBits (firstTreeStage n) jStar (level + 1)
  components : y.regs 4 = 2 ^ componentBits (firstTreeStage n) jStar (level + 1)
  storedLength : y.regs 6 = 2 ^ storageBits (firstTreeStage n) jStar level
  databaseLength : y.regs 16 = n
  firstPayload : y.regs 17 = 3
  payloadBase : y.regs 18 = serverPayloadBase mode W (targetLength (firstTreeStage n) jStar (level + 1))
  payloadLength : y.regs 19 = serverPayloadLength mode n (2 ^ storageBits (firstTreeStage n) jStar level)
  payloadEnd : y.regs 20 = serverPayloadEnd mode W n (targetLength (firstTreeStage n) jStar (level + 1))
    (2 ^ storageBits (firstTreeStage n) jStar level)
  mem : y.mem = x.mem

private theorem packed_end_core_execBounded {W L : ℕ} {x : Data 6} (hW : 0 < W)
    (hlen : Fits W (x.regs 2)) (hend : Fits W (x.regs 1 + packedWordCount W (x.regs 2))) :
    ∃ y, ExecBounded W L packedEndCore x y 9 ∧
      y.regs 0 = x.regs 1 + packedWordCount W (x.regs 2) ∧ y.regs 1 = x.regs 1 ∧
      y.regs 2 = x.regs 2 ∧ y.mem = x.mem := by
  obtain ⟨z, hz, hn, hl, hm, hf⟩ := packed_word_count_code_exec_within
    (x := x) (dst := 0) (len := 2) (width := 3) (rem := 4) (scratch := 5) (by decide) hW hlen
  have hb := hf 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  let y := z.set 0 (z.regs 1 + z.regs 0)
  have hfit : Fits W (z.regs 1 + z.regs 0) := by rwa [hb, hn]
  have hlast : ExecWithin W (.op (.bin .add 0 1 0) : Code Basis.standard 6) z y 1 :=
    ExecWithin.bin hfit
  have hreg : IsRegOnlyCode packedEndCore := by decide
  refine ⟨y, ExecBounded.of_execWithin_regOnly hreg (hz.seq hlast), ?_⟩
  simp +decide [y, Data.set, hn, hb, hl, hm]

private theorem setup_read_header_execBounded {W L n : ℕ} {x : Data 24}
    (hn : x.mem 1 = n) (hL : 1 < L) (hfit : Fits W 1) :
    ∃ y, ExecBounded W L setupReadHeaderCode x y 2 ∧ y.regs 16 = n ∧ y.mem = x.mem := by
  let z := x.set 23 1
  let y := z.set 16 n
  have hz : ExecBounded W L (.op (.const 23 1) : Code Basis.standard 24) x z 1 :=
    ExecBounded.const hfit
  have hy : ExecBounded W L (.op (.load 16 23) : Code Basis.standard 24) z y 1 := by
    simpa [z, y, Data.set, hn] using
      (ExecBounded.load (B := Basis.standard) (w := W) (x := z) (d := 16) (a := 23)
        (by simpa [z, Data.set] using hL))
  exact ⟨y, hz.seq hy, by simp [y, Data.set], rfl⟩

private theorem setup_root_dimensions_execBounded {W L : ℕ} {x : Data 24} (hfit : Fits W 1) :
    ∃ y, ExecBounded W L setupRootDimensionsCode x y 2 ∧
      y.regs 2 = 1 ∧ y.regs 3 = 0 ∧ y.mem = x.mem ∧
      ∀ i, i ≠ 2 → i ≠ 3 → y.regs i = x.regs i := by
  let z := x.set 2 1
  let y := z.set 3 0
  have hz : ExecBounded W L (.op (.const 2 1) : Code Basis.standard 24) x z 1 :=
    ExecBounded.const hfit
  have hy : ExecBounded W L (.op (.const 3 0) : Code Basis.standard 24) z y 1 :=
    ExecBounded.const (hfit.of_le (by decide))
  refine ⟨y, hz.seq hy, by simp +decide [y, z, Data.set], by simp [y, Data.set], rfl, ?_⟩
  intro i hi hj
  simp [y, z, Data.set, hi, hj]

private theorem setup_component_count_execBounded {W L c : ℕ} {x : Data 24}
    (hc : x.regs 3 = c) (hfit : Fits W (2 ^ c)) :
    ∃ y, ExecBounded W L setupComponentCountCode x y 2 ∧
      y.regs 4 = 2 ^ c ∧ y.mem = x.mem ∧ ∀ i, i ≠ 4 → y.regs i = x.regs i := by
  have hone := hfit.of_le Nat.one_le_two_pow
  obtain ⟨y, hy, hpost⟩ : ∃ y, Exec W setupComponentCountCode x y 2 ∧
      y.regs 4 = 2 ^ c ∧ y.mem = x.mem ∧ ∀ i, i ≠ 4 → y.regs i = x.regs i := by
    unfold setupComponentCountCode
    wram_exec (disch := assumption) [hc, Nat.shiftLeft_eq, Nat.one_mul]
    refine ⟨by simp [Data.set], rfl, ?_⟩
    intro i hi
    simp [Data.set, hi]
  exact ⟨y, ExecBounded.of_execWithin_regOnly (by decide) hy.within, hpost⟩

private theorem setup_payload_init_execBounded {W L n D : ℕ} (mode : ServerSetupMode)
    {x : Data 24} (hn : x.regs 16 = n) (hD : x.regs 6 = D) (hfit : Fits W 3) :
    ∃ y, ExecBounded W L (setupPayloadInitCode mode) x y 2 ∧ y.regs 17 = 3 ∧
      y.regs 19 = serverPayloadLength mode n D ∧ y.mem = x.mem ∧
      ∀ i : Fin 24, i.val ≤ 16 → y.regs i = x.regs i := by
  let z := x.set 17 3
  let r : Fin 24 := match mode with | .online => 6 | _ => 16
  let y := z.set 19 (z.regs r)
  have hz : ExecBounded W L (.op (.const 17 3) : Code Basis.standard 24) x z 1 :=
    ExecBounded.const hfit
  have hy : ExecBounded W L (.op (.copy 19 r) : Code Basis.standard 24) z y 1 :=
    ExecBounded.copy
  refine ⟨y, hz.seq hy, by simp +decide [y, z, Data.set], ?_, rfl, ?_⟩
  · cases mode <;> simp +decide [y, z, r, Data.set, hn, hD, serverPayloadLength]
  · intro i hi
    have h₁ : i ≠ 17 := fun he => by
      subst i
      exact (by decide : ¬ _) hi
    have h₂ : i ≠ 19 := fun he => by
      subst i
      exact (by decide : ¬ _) hi
    simp [y, z, Data.set, h₁, h₂]

private theorem setup_query_end_execBounded {W L Q : ℕ} {x : Data 24} (hW : 0 < W)
    (hQ : x.regs 1 = Q) (hb : x.regs 17 = 3) (hfitQ : Fits W Q)
    (hfitEnd : Fits W (3 + packedWordCount W Q)) :
    ∃ y, ExecBounded W L (packedEndCore.rename queryEndBank) x y 9 ∧
      y.regs 18 = 3 + packedWordCount W Q ∧ y.regs 17 = 3 ∧ y.regs 19 = x.regs 19 ∧
      y.mem = x.mem ∧ ∀ i : Fin 24, i.val ≤ 16 → y.regs i = x.regs i := by
  have hlen : Fits W ((x.comap queryEndBank).regs 2) := by
    change Fits W (x.regs 1)
    rwa [hQ]
  have hend : Fits W ((x.comap queryEndBank).regs 1 +
      packedWordCount W ((x.comap queryEndBank).regs 2)) := by
    change Fits W (x.regs 17 + packedWordCount W (x.regs 1))
    rwa [hb, hQ]
  obtain ⟨y, hy, ⟨he, hbase, hquery, hm⟩, hf⟩ := TreeMain.execBounded_rename_post
    (show queryEndBank.Injective by decide) (packed_end_core_execBounded hW hlen hend (L := L))
  change y.regs 18 = x.regs 17 + packedWordCount W (x.regs 1) at he
  change y.regs 17 = x.regs 17 at hbase
  change y.regs 1 = x.regs 1 at hquery
  refine ⟨y, hy, by rwa [hb, hQ] at he, hbase.trans hb, hf 19 (by decide), hm, ?_⟩
  intro i hi
  by_cases h : i = 1
  · rwa [h]
  · apply hf i
    intro j he
    rw [← he] at hi
    fin_cases j <;> first | exact h he.symm | exact (by decide : ¬ _) hi

private theorem setup_payload_base_execBounded {W L Q P : ℕ} (mode : ServerSetupMode)
    {x : Data 24} (hW : 0 < W) (hQ : x.regs 1 = Q) (hb : x.regs 17 = 3)
    (hfitQ : Fits W Q) (hfitEnd : Fits W (serverPayloadBase mode W Q + packedWordCount W P)) :
    ∃ y, ExecBounded W L (setupPayloadBaseCode mode) x y 9 ∧
      y.regs 18 = serverPayloadBase mode W Q ∧ y.regs 17 = 3 ∧ y.regs 19 = x.regs 19 ∧
      y.mem = x.mem ∧ ∀ i : Fin 24, i.val ≤ 16 → y.regs i = x.regs i := by
  have hbase : Fits W (serverPayloadBase mode W Q) := hfitEnd.of_le (Nat.le_add_right _ _)
  cases mode with
  | prep =>
    let y := x.set 18 (x.regs 17)
    have he : ExecBounded W L (.op (.copy 18 17) : Code Basis.standard 24) x y 1 := ExecBounded.copy
    refine ⟨y, he.mono (by decide), ?_, ?_, ?_, rfl, ?_⟩
    · simp [y, Data.set, hb, serverPayloadBase]
    · simpa +decide [y, Data.set] using hb
    · simp +decide [y, Data.set]
    · intro i hi
      have hne : i ≠ 18 := fun he => by
        subst i
        exact (by decide : ¬ _) hi
      simp [y, Data.set, hne]
  | online | direct => exact setup_query_end_execBounded hW hQ hb hfitQ hbase

private theorem setup_payload_end_execBounded {W L B P : ℕ} {x : Data 24} (hW : 0 < W)
    (hbase : x.regs 18 = B) (hlen : x.regs 19 = P) (hfitP : Fits W P)
    (hfitEnd : Fits W (B + packedWordCount W P)) :
    ∃ y, ExecBounded W L (packedEndCore.rename payloadEndBank) x y 9 ∧
      y.regs 20 = B + packedWordCount W P ∧ y.regs 18 = B ∧ y.regs 19 = P ∧
      y.regs 17 = x.regs 17 ∧ y.mem = x.mem ∧ ∀ i : Fin 24, i.val ≤ 16 → y.regs i = x.regs i := by
  have hlen' : Fits W ((x.comap payloadEndBank).regs 2) := by
    change Fits W (x.regs 19)
    rwa [hlen]
  have hend : Fits W ((x.comap payloadEndBank).regs 1 +
      packedWordCount W ((x.comap payloadEndBank).regs 2)) := by
    change Fits W (x.regs 18 + packedWordCount W (x.regs 19))
    rwa [hbase, hlen]
  obtain ⟨y, hy, ⟨he, hb, hp, hm⟩, hf⟩ := TreeMain.execBounded_rename_post
    (show payloadEndBank.Injective by decide) (packed_end_core_execBounded hW hlen' hend (L := L))
  change y.regs 20 = x.regs 18 + packedWordCount W (x.regs 19) at he
  change y.regs 18 = x.regs 18 at hb
  change y.regs 19 = x.regs 19 at hp
  refine ⟨y, hy, by rwa [hbase, hlen] at he, hb.trans hbase, hp.trans hlen, hf 17 (by decide), hm, ?_⟩
  intro i hi
  apply hf i
  intro j he
  rw [← he] at hi
  fin_cases j <;> exact (by decide : ¬ _) hi

set_option maxHeartbeats 900000 in
/-- Only address `1` is read during setup. The caller supplies the level-wise word fits and
admits the first free input address as an arithmetic value. -/
theorem server_setup_code_execBounded {W L n jStar level : ℕ} (mode : ServerSetupMode)
    {x : Data 24} (hheader : x.mem 1 = n) (hL : 1 < L) (hn : 2 ≤ n)
    (hfit : Fits W (2 * n)) (hstage : (level + 1) * jStar ≤ firstTreeStage n)
    (hfits : ∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i)
    (hend : Fits W (serverPayloadEnd mode W n (targetLength (firstTreeStage n) jStar (level + 1))
      (2 ^ storageBits (firstTreeStage n) jStar level))) :
    ∃ y, ExecBounded W L (serverSetupCode mode jStar level) x y (serverSetupTime n jStar level) ∧
      ServerSetupResult mode W n jStar level x y := by
  let J := firstTreeStage n
  let Q := targetLength J jStar (level + 1)
  let D := 2 ^ storageBits J jStar level
  let C := componentBits J jStar (level + 1)
  have hW : 0 < W := by
    by_contra! h
    have hzero : W = 0 := by omega
    simp [Fits, hzero] at hfit
    omega
  have hone := hfit.of_le (show 1 ≤ 2 * n by omega)
  have hthree := hfit.of_le (show 3 ≤ 2 * n by omega)
  have hnfit := hfit.of_le (show n ≤ 2 * n by omega)
  have hJfit : Fits W J := (hfits 0 (Nat.zero_le _)).caps.of_le (by
    calc
      J ≤ (J + 1) ^ 2 := by
        rw [pow_two]
        exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      _ ≤ (selectorDegree jStar 0 + 2) * (J + 1) ^ 2 :=
        Nat.le_mul_of_pos_left _ (by omega))
  have hQfit : Fits W Q := (hfits level le_rfl).query.of_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hDfit : Fits W D := (hfits level le_rfl).stored
  have hCfit : Fits W (2 ^ C) := hDfit.of_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  have hPfit : Fits W (serverPayloadLength mode n D) := by
    cases mode <;> first | exact hnfit | exact hDfit
  obtain ⟨a, ha, han, ham⟩ := setup_read_header_execBounded hheader hL hone
  have hstageIn : (a.comap setupStageBank).regs 0 = n := han
  obtain ⟨b, hb, ⟨hbm, hbn, hbJ, hbW⟩, _⟩ := TreeMain.execBounded_rename_post
    (show setupStageBank.Injective by decide) (x := a) (L := L)
    (by
      obtain ⟨u, hu, hdata⟩ := TwoClient.stage_code_exec _ hn hstageIn hfit
      exact ⟨u, ExecBounded.of_execWithin_regOnly stage_regOnly hu, hdata⟩)
  change b.regs 16 = n at hbn
  change b.regs 0 = J at hbJ
  change b.regs 1 = lagrangeWidth J at hbW
  obtain ⟨c, hc, hcA, hcC, hcm, hcf⟩ := setup_root_dimensions_execBounded (x := b) (L := L) hone
  have h₀ : (c.comap setupLengthBank).regs 0 = J := (hcf 0 (by decide) (by decide)).trans hbJ
  have h₁ : (c.comap setupLengthBank).regs 1 = lagrangeWidth J := (hcf 1 (by decide) (by decide)).trans hbW
  have h₂ : (c.comap setupLengthBank).regs 2 = 1 := hcA
  have h₃ : (c.comap setupLengthBank).regs 3 = 0 := hcC
  obtain ⟨d, hd, ⟨hdJ, hdQ, hdA, hdC, hdD, hdm⟩, hdf⟩ := TreeMain.execBounded_rename_post
    (Fin.castAdd_injective 16 8) (x := c)
    (setup_dimensions_execBounded (L := L) hstage hJfit hfits h₀ h₁ h₂ h₃)
  change d.regs 0 = J at hdJ
  change d.regs 1 = Q at hdQ
  change d.regs 2 = outputCount J jStar (level + 1) at hdA
  change d.regs 3 = C at hdC
  change d.regs 6 = D at hdD
  have hdn : d.regs 16 = n := (hdf 16 (by decide)).trans
    ((hcf 16 (by decide) (by decide)).trans hbn)
  obtain ⟨e, he, heC, hem, hef⟩ := setup_component_count_execBounded (L := L) hdC hCfit
  have hes (i : Fin 24) (hi : i ≠ 4) := hef i hi
  have hen := (hes 16 (by decide)).trans hdn
  have heQ := (hes 1 (by decide)).trans hdQ
  have heD := (hes 6 (by decide)).trans hdD
  obtain ⟨f, hf, hfB, hfP, hfm, hff⟩ := setup_payload_init_execBounded mode (L := L) hen heD hthree
  obtain ⟨g, hg, hgB, hgFirst, hgP, hgm, hgf⟩ := setup_payload_base_execBounded mode (L := L) hW
    ((hff 1 (by decide)).trans heQ) hfB hQfit hend
  obtain ⟨y, hy, hyEnd, hyB, hyP, hyFirst, hym, hyf⟩ := setup_payload_end_execBounded (L := L) hW
    hgB (hgP.trans hfP) hPfit hend
  have hyFrame (i : Fin 24) (hi : i.val ≤ 16) : y.regs i = e.regs i :=
    (hyf i hi).trans ((hgf i hi).trans (hff i hi))
  refine ⟨y, (ha.seq (hb.seq (hc.seq (hd.seq (he.seq (hf.seq (hg.seq hy))))))).mono ?_, ?_⟩
  · unfold serverSetupTime
    omega
  · exact ⟨(hyFrame 0 (by decide)).trans ((hes 0 (by decide)).trans hdJ),
      (hyFrame 1 (by decide)).trans heQ,
      (hyFrame 2 (by decide)).trans ((hes 2 (by decide)).trans hdA),
      (hyFrame 3 (by decide)).trans ((hes 3 (by decide)).trans hdC),
      (hyFrame 4 (by decide)).trans heC, (hyFrame 6 (by decide)).trans heD,
      (hyFrame 16 (by decide)).trans hen, hyFirst.trans hgFirst, hyB, hyP, hyEnd,
      hym.trans (hgm.trans (hfm.trans (hem.trans (hdm.trans (hcm.trans (hbm.trans ham))))))⟩

/-- The packed input endpoint is bounded by the uncompressed logical lengths. -/
theorem server_payload_end_le (mode : ServerSetupMode) {W : ℕ} (hW : 0 < W) (n Q D : ℕ) :
    serverPayloadEnd mode W n Q D ≤ 3 + Q + serverPayloadLength mode n D := by
  have hcount := packed_word_count_le hW (serverPayloadLength mode n D)
  have hquery := packed_word_count_le hW Q
  cases mode <;> simp only [serverPayloadEnd, serverPayloadBase] <;> omega

/-- Setup arithmetic apart from computing the first stage is quadratic in that stage. -/
theorem server_setup_time_le {n jStar level : ℕ} (hJ : 1 ≤ firstTreeStage n) :
    serverSetupTime n jStar level ≤ TwoClient.stageSteps n +
      70 * (2 ^ jStar * firstTreeStage n ^ 2) * (level + 1) + 28 := by
  let J := firstTreeStage n
  let B := 70 * (2 ^ jStar * J ^ 2)
  have hstep (i : ℕ) : lengthStepTime J jStar i ≤ B := by
    have ht := length_table_time_le (jStar := jStar) hJ [0] i
    simp only [lengthTableTime, List.length_cons, List.length_nil, zero_add, mul_one] at ht
    dsimp only [B, J]
    omega
  have hdim : serverDimensionTime J jStar level ≤ B * (level + 1) := by
    induction level with
    | zero => simpa only [serverDimensionTime, zero_add, mul_one] using hstep 0
    | succ i ih =>
      rw [serverDimensionTime, show i + 1 + 1 = (i + 1).succ from rfl, Nat.mul_succ]
      exact Nat.add_le_add ih (hstep (i + 1))
  exact Nat.add_le_add_right (Nat.add_le_add_left hdim _) _

private theorem fits_for_level_of_small_dimensions {W n jStar level : ℕ} (hn : 2 ≤ n)
    (hcut : 2 ^ jStar + 2 ≤ n) (hW : logWidth 4 n ≤ W)
    (hstore : logWidth (storageWidth jStar level) n ≤ W)
    (hN : targetLength (firstTreeStage n) jStar level ≤ n)
    (hQ : targetLength (firstTreeStage n) jStar (level + 1) ≤ n)
    (hR : outputCount (firstTreeStage n) jStar (level + 1) ≤ n) :
    LevelFits W (firstTreeStage n) jStar level := by
  let J := firstTreeStage n
  let N := targetLength J jStar level
  let Q := targetLength J jStar (level + 1)
  let A := TreeClient.maskLength N (answerCap J jStar level)
  have hA : A ≤ n := (Nat.le_mul_of_pos_left A (output_count_pos J jStar level)).trans hR
  have hJn : J ≤ n := by
    calc
      J ≤ Nat.clog 2 n := by
        rw [show J = firstTreeStage n from rfl, TwoClient.first_tree_stage_eq_log_clog hn]
        exact Nat.log_le_self ..
      _ ≤ lagrangeWidth J := clog_le_lagrange_width n
      _ ≤ N := target_length_mono J jStar (Nat.zero_le level)
      _ ≤ n := hN
  have hfit (x : ℕ) (hx : x ≤ (n + 1) ^ 3) : Fits W x :=
    fits_of_lt_succ_pow hW (hx.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide : 3 < 4)))
  have hmult (k : ℕ) (hk : k ≤ n) : Fits W (k * (N + 1)) := by
    apply hfit
    calc
      k * (N + 1) ≤ (n + 1) * (n + 1) :=
        Nat.mul_le_mul (hk.trans (Nat.le_succ n)) (Nat.succ_le_succ hN)
      _ = (n + 1) ^ 2 := (pow_two _).symm
      _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  refine ⟨stored_length_fits hn hstore, ?_, hmult Q hQ, hmult A hA,
    fits_of_le_of_log_width (by decide) hW hR⟩
  apply hfit
  have he : selectorDegree jStar level + 2 ≤ n :=
    (Nat.add_le_add_right (selectorDegree_le ..) _).trans hcut
  change (selectorDegree jStar level + 2) * (J + 1) ^ 2 ≤ (n + 1) ^ 3
  calc
    _ ≤ (n + 1) * (n + 1) ^ 2 := Nat.mul_le_mul (he.trans (Nat.le_succ n))
      (Nat.pow_le_pow_left (Nat.succ_le_succ hJn) _)
    _ = _ := (pow_succ' (n + 1) 2).symm

/-- A width multiplier admitting every earlier dimension and the packed input endpoint. -/
def serverSetupWidth (jStar level : ℕ) : ℕ :=
  5 + ∑ i ∈ range (level + 1), storageWidth jStar i

/-- Communication at most `n` gives a common width for the fixed leaf setup. The
extra width above the dimension calculations admits the packed input endpoint. -/
theorem server_setup_fits_of_comm_le {W n t jStar level : ℕ} (mode : ServerSetupMode)
    (cfg : Configuration jStar) (hn : 4 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (hLevel : level < (tree t).height) (hcut : 2 ^ jStar + 2 ≤ n)
    (hW : logWidth (serverSetupWidth jStar level) n ≤ W) :
    Fits W (2 * n) ∧ (∀ i ≤ level, LevelFits W (firstTreeStage n) jStar i) ∧
      Fits W (serverPayloadEnd mode W n (targetLength (firstTreeStage n) jStar (level + 1))
        (2 ^ storageBits (firstTreeStage n) jStar level)) := by
  let J := firstTreeStage n
  let Q := targetLength J jStar (level + 1)
  let D := 2 ^ storageBits J jStar level
  let k := 4 + ∑ i ∈ range (level + 1), storageWidth jStar i
  let V := logWidth k n
  have hk_eq : k + 1 = serverSetupWidth jStar level := by
    unfold k serverSetupWidth
    omega
  have hV : V + 1 ≤ W := by
    apply le_trans _ hW
    rw [← hk_eq]
    change k * (Nat.log 2 n + 1) + 1 ≤ (k + 1) * (Nat.log 2 n + 1)
    rw [Nat.add_mul k 1, one_mul]
    omega
  have hVW : V ≤ W := (Nat.le_succ V).trans hV
  have hV₄ : logWidth 4 n ≤ V := logWidth_mono (Nat.le_add_right ..) le_rfl
  have hWpos : 0 < W := by omega
  have hsize (i : ℕ) (hi : i ≤ level) : LevelFits V J jStar i := by
    have h₁ := level_lengths_le_comm cfg (by omega : 2 ≤ n) ht hJ (level := i + 1) (by omega)
    have h₀ := level_lengths_le_comm cfg (by omega : 2 ≤ n) ht hJ (level := i) (by omega)
    have hk : storageWidth jStar i ≤ k :=
      (Finset.single_le_sum (f := storageWidth jStar) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (by omega))).trans (Nat.le_add_left _ _)
    exact fits_for_level_of_small_dimensions (by omega) hcut hV₄ (logWidth_mono hk le_rfl)
      (h₀.1.trans hComm) (h₁.1.trans hComm) (h₁.2.trans hComm)
  have hfit (x : ℕ) (hx : x ≤ 3 + 2 * n) : Fits V x := by
    apply fits_of_lt_succ_pow hV₄
    apply hx.trans_lt
    have hsmall : 3 + 2 * n < (n + 1) ^ 2 := by nlinarith
    exact hsmall.trans_le (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have hQ : Q ≤ n := (level_lengths_le_comm cfg (by omega) ht hJ hLevel).1.trans hComm
  have hleft := hfit (3 + Q) (by omega)
  have hright : Fits V (serverPayloadLength mode n D) := by
    cases mode
    · exact hfit n (by omega)
    · exact (hsize level le_rfl).stored
    · exact hfit n (by omega)
  have hend : Fits (V + 1) (serverPayloadEnd mode W n Q D) := by
    unfold Fits at hleft hright ⊢
    rw [pow_succ, Nat.mul_two]
    exact (server_payload_end_le mode hWpos n Q D).trans_lt (Nat.add_lt_add hleft hright)
  refine ⟨(hfit _ (by omega)).mono hVW, fun i hi => ?_, hend.mono hV⟩
  obtain ⟨d, c, q, a, r⟩ := hsize i hi
  exact ⟨d.mono hVW, c.mono hVW, q.mono hVW, a.mono hVW, r.mono hVW⟩

/-- Setup on a concrete leaf needs the eventual communication bound and its chosen width. -/
theorem server_setup_code_execBounded_at_leaf {W L n t jStar level : ℕ} (mode : ServerSetupMode)
    (cfg : Configuration jStar) (hn : 4 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (hComm : (scheme cfg n t (by omega) ht hJ).toPIRScheme.comm ≤ n)
    (b : Fin (t + 1)) (hDepth : (tree t).leafDepth (leaves t b) = level + 1)
    (hcut : 2 ^ jStar + 2 ≤ n) (hW : logWidth (serverSetupWidth jStar level) n ≤ W)
    {x : Data 24} (hheader : x.mem 1 = n) (hL : 1 < L) :
    ∃ y, ExecBounded W L (serverSetupCode mode jStar level) x y (serverSetupTime n jStar level) ∧
      ServerSetupResult mode W n jStar level x y := by
  have hdepth_le := leaf_depth_le_height (tree t) (leaves t b)
  have hlevel : level < (tree t).height := by omega
  have hstage : (level + 1) * jStar ≤ firstTreeStage n :=
    (Nat.mul_le_mul_right _ ((Nat.succ_le_of_lt hlevel).trans (tree_height_le t))).trans hJ.le
  obtain ⟨hfit, hfits, hend⟩ := server_setup_fits_of_comm_le mode cfg hn ht hJ hComm hlevel hcut hW
  exact server_setup_code_execBounded mode hheader hL (by omega) hfit hstage hfits hend

/-- The three computed dimensions are exactly the lengths of the concrete leaf. -/
theorem ServerSetupResult.scheme_lengths {W n t jStar level : ℕ} {mode : ServerSetupMode}
    {x y : Data 24} (h : ServerSetupResult mode W n jStar level x y)
    (cfg : Configuration jStar) (hn : 2 ≤ n) (ht : 2 ≤ t)
    (hJ : Nat.clog 2 (t + 1) * jStar < firstTreeStage n)
    (b : Fin (t + 1)) (hDepth : (tree t).leafDepth (leaves t b) = level + 1) :
    let P := scheme cfg n t hn ht hJ
    y.regs 1 = P.qlen b ∧ y.regs 2 = P.alen b ∧ y.regs 6 = P.dlen b := by
  have hq := scheme_queryLength cfg hn ht hJ b
  have ha := scheme_answerLength cfg hn ht hJ b
  rw [hDepth] at hq ha
  have hd := (scheme_storageLength cfg hn ht hJ b level hDepth).trans
    (stored_length_eq_two_pow (firstTreeStage n) jStar level)
  exact ⟨h.queryLength.trans hq.symm, h.answerLength.trans ha.symm, h.storedLength.trans hd.symm⟩

end DesignPIR.Lib.TreeServers
