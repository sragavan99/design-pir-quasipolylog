import DesignPIR.Statements.Depir

/-! # The probe statements with one common string imply the forms with a string per server

Each statement below takes the conclusion of a probe theorem, stated for a scheme with one
common preprocessed string, and gives the same conclusion for a scheme in which every server
has its own preprocessing map and stored length, all equal here. The storage bound becomes a
bound at each server, and the probe and gate bounds are read from that server's string. -/

namespace DesignPIR.Sanity

open DesignPIR.Statements

/-- `thm:depir-two` with a preprocessing map and stored length for each server. -/
theorem thm_depir_two_probes_per_server (h : thm_depir_two_probes) :
    ∃ Cα Ccomm : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage Kanswer : ℝ) (n₀ : ℕ),
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
          P.DepirTwoConclusion α ε Ccomm Kstorage Kanswer := by
  obtain ⟨Cα, Ccomm, h⟩ := h
  refine ⟨Cα, Ccomm, fun ε h0 h1 => ?_⟩
  obtain ⟨α, Kstorage, Kanswer, n₀, hα, hn₀, hn⟩ := h ε h0 h1
  refine ⟨α, Kstorage, Kanswer, n₀, hα, hn₀, fun n hn' => ?_⟩
  obtain ⟨P, hc, hp, hs, hb⟩ := hn n hn'
  exact ⟨P.toPreprocessedPIRScheme, hc, hp, fun b => ⟨(hb b).1, hs, (hb b).2⟩⟩

/-- `thm:depir-t` with a preprocessing map and stored length for each server. The block
clause for `t ≥ 2` is dropped. -/
theorem thm_depir_t_probes_per_server (h : thm_depir_t_probes) :
    ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ (α Ccomm Kstorage Kanswer : ℝ) (n₀ : ℕ), 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n (t + 1),
          P.DepirTConclusion α ε Ccomm Kstorage Kanswer := by
  intro t ht ε hε
  obtain ⟨α, Ccomm, Kstorage, Kanswer, n₀, hn₀, hn⟩ := h t ht ε hε
  refine ⟨α, Ccomm, Kstorage, Kanswer, n₀, hn₀, fun n hn' => ?_⟩
  obtain ⟨P, ⟨hc, hp, hcomm, hs, hb⟩, -⟩ := hn n hn'
  exact ⟨P.toPreprocessedPIRScheme, hc, hp, hcomm, fun b => ⟨hs, hb b⟩⟩

/-- `thm:intro-depir` with a preprocessing map and stored length for each server. -/
theorem thm_intro_depir_probes_per_server (h : thm_intro_depir_probes) :
    ∃ Cα Ccomm : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (α Kstorage : ℝ) (n₀ : ℕ),
        α ≤ (2 : ℝ) ^ (Cα * Real.logb 2 (2 / ε) ^ 3) ∧ 2 ≤ n₀ ∧
        ∀ n ≥ n₀, ∃ P : PreprocessedPIRScheme n 2,
          P.IntroDepirConclusion α Ccomm Kstorage := by
  obtain ⟨Cα, Ccomm, h⟩ := h
  refine ⟨Cα, Ccomm, fun ε h0 h1 => ?_⟩
  obtain ⟨α, Kstorage, n₀, hα, hn₀, hn⟩ := h ε h0 h1
  refine ⟨α, Kstorage, n₀, hα, hn₀, fun n hn' => ?_⟩
  obtain ⟨P, hc, hp, hcomm, hs⟩ := hn n hn'
  exact ⟨P.toPreprocessedPIRScheme, hc, hp, hcomm, fun _ => hs⟩

/-- `cor:probe-only` with a preprocessing map and stored length for each server. The block
clause for `t ≥ 2` is dropped. -/
theorem cor_probe_only_per_server (h : cor_probe_only) :
    ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∃ α Kstorage Kprobes Kcomm : ℝ, ∀ n : ℕ, 2 ≤ n →
        ∃ P : PreprocessedPIRScheme n (t + 1),
          P.toPIRScheme.Correct (pirTask n) ∧ P.toPIRScheme.TPrivate t ∧
          (P.toPIRScheme.comm : ℝ) ≤ Kcomm * (n : ℝ) ^ ε ∧
          ∀ b : Fin (t + 1),
            (P.dlen b : ℝ) ≤ Kstorage * (n : ℝ) ^ α ∧
            (P.alen b : ℝ) ≤ Kprobes * (n : ℝ) ^ ε ∧
            ReadsOnly (P.prep b) (P.toPIRScheme.answer b) := by
  intro t ht ε hε
  obtain ⟨α, Kstorage, Kprobes, Kcomm, hn⟩ := h t ht ε hε
  refine ⟨α, Kstorage, Kprobes, Kcomm, fun n hn' => ?_⟩
  obtain ⟨P, hc, hp, hcomm, hs, hb, -⟩ := hn n hn'
  exact ⟨P.toPreprocessedPIRScheme, hc, hp, hcomm, fun b => ⟨hs, (hb b).1, (hb b).2⟩⟩

end DesignPIR.Sanity
