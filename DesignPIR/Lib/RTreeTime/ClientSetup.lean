import DesignPIR.Lib.TreeBuild.ClientSetup
import DesignPIR.Lib.RTreeTime.ClientArrays

/-! Address bounds for the tree client's fixed-depth metadata rows. -/

open private dimensionsBank storeClientField recordClientLevel recordClientLevel_exec
  from DesignPIR.Lib.TreeBuild.ClientSetup

namespace DesignPIR.Lib.RTreeTime

open Cslib.WordRAM TreeBuild TreeClient TreeServers

private theorem store_client_field_bounded {W L offset steps : ℕ} {source : Fin 21} {x y : Data 21}
    (h : Exec W (storeClientField offset source) x y steps)
    (hAddr : x.regs 17 + offset < L) :
    ExecBoundedExact W L (storeClientField offset source) x y steps := by
  unfold storeClientField at h ⊢
  cases h with
  | seq hc he =>
    cases he with
    | seq hAdd hStore =>
      refine .seq (.of_exec_regOnly trivial hc) (.seq (.of_exec_regOnly trivial hAdd) ?_)
      cases hc with
      | op hc =>
        obtain ⟨_, rfl⟩ := Data.put_eq_some.mp hc
        cases hAdd with
        | op ha =>
          rw [Op.eval_bin] at ha
          obtain ⟨_, rfl⟩ := Data.put_eq_some.mp ha
          cases hStore with
          | op hs =>
            refine .op ?_ hs
            change _ < L
            simpa [Data.set, BinOp.eval] using hAddr

private theorem store_client_field_seq_bounded {W L offset steps : ℕ} {source : Fin 21}
    {c : Code Basis.standard 21} {x y : Data 21}
    (h : Exec W (.seq (storeClientField offset source) c) x y steps)
    (hAddr : x.regs 17 + offset < L)
    (hRest : ∀ {z m}, z.regs 17 = x.regs 17 → Exec W c z y m → ExecBoundedExact W L c z y m) :
    ExecBoundedExact W L (.seq (storeClientField offset source) c) x y steps := by
  cases h with
  | seq hField hTail =>
    exact .seq (store_client_field_bounded hField hAddr) (hRest
      (hField.regs_eq (by change (storeClientField 0 0).Preserves 17; decide)) hTail)

private theorem record_client_level_bounded {W L level count steps : ℕ} {x y : Data 21}
    (h : Exec W (recordClientLevel level count) x y steps)
    (hAddr : x.regs 17 + 7 * level + 6 < L) :
    ExecBoundedExact W L (recordClientLevel level count) x y steps := by
  unfold recordClientLevel at h ⊢
  refine store_client_field_seq_bounded h (by omega) ?_
  intro x1 _ hx1 h1
  refine store_client_field_seq_bounded h1 (by rw [hx1]; omega) ?_
  intro x2 _ hx2 h2
  refine store_client_field_seq_bounded h2 (by rw [hx2, hx1]; omega) ?_
  intro x3 _ hx3 h3
  refine store_client_field_seq_bounded h3 (by rw [hx3, hx2, hx1]; omega) ?_
  intro x4 _ hx4 h4
  refine store_client_field_seq_bounded h4 (by rw [hx4, hx3, hx2, hx1]; omega) ?_
  intro x5 _ hx5 h5
  refine store_client_field_seq_bounded h5 (by rw [hx5, hx4, hx3, hx2, hx1]; omega) ?_
  intro x6 _ hx6 h6
  refine store_client_field_seq_bounded h6 (by rw [hx6, hx5, hx4, hx3, hx2, hx1]; omega) ?_
  intro x7 _ hx7 h7
  exact .of_exec_regOnly ⟨trivial, trivial, trivial, trivial, trivial⟩ h7

set_option maxHeartbeats 1200000 in
/-- The dimensions advance after each stored row, and memory outside the written rows is preserved. -/
private theorem client_setup_levels_execBounded {W L J jStar base level : ℕ} (counts : List ℕ) {x : Data 21}
    (hstage : (level + counts.length) * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar level)
    (hR : x.regs 2 = outputCount J jStar level) (hbase : x.regs 17 = base)
    (haddr : Fits W (base + 7 * (level + counts.length)))
    (hbelow : base + 7 * (level + counts.length) ≤ L)
    (hfits : ∀ i < counts.length, MessageDimensionsFit W J jStar (level + i))
    (hcounts : ∀ count ∈ counts, Fits W count)
    (hseed : Fits W (x.regs 16 + weightedSeed J jStar counts level)) :
    ∃ y, ExecBounded W L (clientSetupLevelsCode jStar counts level) x y
        (clientSetupLevelsTime J jStar counts level) ∧
      (∀ i < counts.length, ∀ tag : Fin 7,
        y.mem (base + 7 * (level + i) + tag.val) = clientLevelValues J jStar (level + i) tag) ∧
      (∀ p, p < base + 7 * level ∨ base + 7 * (level + counts.length) ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = x.regs 16 + weightedSeed J jStar counts level ∧
      y.regs 17 = base ∧ y.regs 0 = J := by
  induction counts generalizing level x with
  | nil =>
    refine ⟨x.set 0 (x.regs 0), ExecBounded.copy, ?_, ?_, ?_⟩
    · simp
    · intros
      rfl
    · wram_simp [weightedSeed, hbase, hJ]
  | cons count counts ih =>
    have hstage₀ : level * jStar ≤ J :=
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hstage
    have hf₀ : MessageDimensionsFit W J jStar level := by
      simpa only [Nat.add_zero] using hfits 0 (by simp)
    obtain ⟨u, hu, huJ, huN, huR, huQ, huA, huR', huCapA, huCapQ, huMem⟩ :=
      messageDimensionsCode_execWithin (x := x.comap dimensionsBank) hstage₀ hJ hN hR hf₀
    have hb : dimensionsBank.Injective := Fin.castAdd_injective 16 5
    let z := u.extend dimensionsBank x
    have hz : ExecBounded W L ((messageDimensionsCode jStar level).rename dimensionsBank) x z
        (messageDimensionsTime J jStar level) := by
      obtain ⟨m, hm, huExact⟩ := hu
      exact ⟨m, hm, TreeMain.execBoundedExact_rename hb
        (ExecBoundedExact.of_exec_regOnly (by
          change IsRegOnlyCode (messageDimensionsCode 0 0)
          decide) huExact)⟩
    have hzRegs (i : Fin 16) : z.regs (dimensionsBank i) = u.regs i := hb.extend_apply ..
    have hzSeed : z.regs 16 = x.regs 16 := Function.extend_apply' _ _ _ (by decide)
    have hzBase : z.regs 17 = base := (Function.extend_apply' _ _ _ (by decide)).trans hbase
    have haddr₀ : Fits W (base + 7 * level + 6) := haddr.of_le (by simp; omega)
    have hseed₀ : Fits W (z.regs 16 + count * targetLength J jStar (level + 1)) := by
      rw [hzSeed]
      exact hseed.of_le (by simp only [weightedSeed]; omega)
    obtain ⟨v, hv, hvTable, hvMem, hvSeed, hvBase, hvJ, hvN, hvR⟩ :=
      recordClientLevel_exec hzBase ((hzRegs 1).trans huN) ((hzRegs 2).trans huR)
        ((hzRegs 4).trans huQ) ((hzRegs 5).trans huA) ((hzRegs 6).trans huR')
        ((hzRegs 10).trans huCapQ) ((hzRegs 8).trans huCapA)
        (hcounts count (by simp)) haddr₀ hseed₀
    have hvBound : ExecBounded W L (recordClientLevel level count) z v 26 :=
      (record_client_level_bounded hv (by rw [hzBase]; simp at hbelow; omega)).within
    have htail : level + 1 + counts.length = level + (count :: counts).length := by simp; omega
    have hvFits (i : ℕ) (hi : i < counts.length) : MessageDimensionsFit W J jStar (level + 1 + i) := by
      rw [show level + 1 + i = level + (i + 1) by omega]
      exact hfits (i + 1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
    have hseedTail : v.regs 16 + weightedSeed J jStar counts (level + 1) =
        x.regs 16 + weightedSeed J jStar (count :: counts) level := by
      rw [hvSeed, hzSeed, weightedSeed, Nat.add_assoc]
    obtain ⟨y, hy, hyTable, hyMem, hySeed, hyBase, hyJ⟩ := ih (level := level + 1) (x := v)
      (by simpa only [htail] using hstage) (hvJ.trans ((hzRegs 0).trans huJ)) hvN hvR hvBase
      (by simpa only [htail] using haddr) (by simpa only [htail] using hbelow) hvFits
      (fun a ha => hcounts a (List.mem_cons_of_mem _ ha)) (by rwa [hseedTail])
    refine ⟨y, (hz.seq (hvBound.seq hy)).mono (by simp only [clientSetupLevelsTime]; omega),
      ?_, ?_, hySeed.trans hseedTail, hyBase, hyJ⟩
    · intro i hi tag
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [hyMem _ (Or.inl (by have := tag.isLt; omega)), hvTable]
      | succ i =>
        rw [show level + (i + 1) = level + 1 + i by omega]
        exact hyTable i (Nat.lt_of_succ_lt_succ hi) tag
    · intro p hp
      exact (hyMem p (hp.imp (by omega) (fun h => by simpa only [htail] using h))).trans
        ((hvMem p (hp.imp id (by simp; omega))).trans (congrFun huMem p))

/-- The client-only setup computes the exact depth table and seed length of the tree. -/
theorem client_setup_execBounded {W L J jStar base : ℕ} (T : ServerTree) {x : Data 21}
    (hstage : T.height * jStar ≤ J)
    (hJ : x.regs 0 = J) (hN : x.regs 1 = targetLength J jStar 0)
    (hR : x.regs 2 = 1) (hseed₀ : x.regs 16 = 0) (hbase : x.regs 17 = base)
    (haddr : Fits W (base + 7 * T.height)) (hbelow : base + 7 * T.height ≤ L)
    (hfits : ∀ i < T.height, MessageDimensionsFit W J jStar i)
    (hcounts : ∀ count ∈ depthWeights T, Fits W count)
    (hseed : Fits W (seedLength J jStar T 0)) :
    ∃ y, ExecBounded W L (clientSetupCode T jStar) x y (clientSetupTime J jStar T) ∧
      (∀ i < T.height, ∀ tag : Fin 7,
        y.mem (base + 7 * i + tag.val) = clientLevelValues J jStar i tag) ∧
      (∀ p, p < base ∨ base + 7 * T.height ≤ p → y.mem p = x.mem p) ∧
      y.regs 16 = seedLength J jStar T 0 ∧ y.regs 17 = base ∧ y.regs 0 = J := by
  simpa only [depth_weights_length, Nat.zero_add, Nat.mul_zero, Nat.add_zero, hseed₀,
    weighted_seed_eq_seed_length, clientSetupCode, clientSetupTime] using
    client_setup_levels_execBounded (base := base) (level := 0) (depthWeights T)
      (by simpa only [depth_weights_length, Nat.zero_add] using hstage) hJ hN hR hbase
      (by simpa only [depth_weights_length, Nat.zero_add] using haddr)
      (by simpa only [depth_weights_length, Nat.zero_add] using hbelow)
      (fun i hi => by simpa only [Nat.zero_add] using hfits i (by simpa only [depth_weights_length] using hi))
      hcounts (by simpa only [hseed₀, Nat.zero_add, weighted_seed_eq_seed_length] using hseed)

end DesignPIR.Lib.RTreeTime
