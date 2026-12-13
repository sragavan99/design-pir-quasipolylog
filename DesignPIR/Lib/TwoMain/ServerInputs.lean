import DesignPIR.Lib.RamKit.PackedLayout

/-! # Word fit of the packed database and server inputs -/

namespace DesignPIR.Lib.TwoMain

open Cslib.WordRAM DesignPIR.WordRAM

/-- A two-word header can be attached to a fitting list when its resulting length fits. -/
theorem inputFits_header {W u v : ℕ} {xs : List ℕ}
    (hu : Fits W u) (hv : Fits W v) (hxs : ∀ x ∈ xs, Fits W x)
    (hlen : Fits W (xs.length + 2)) : InputFits W ([u, v] ++ xs) := by
  refine ⟨?_, ?_⟩
  · simpa only [List.length_append, List.length_cons, List.length_nil, Nat.add_comm] using hlen
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with ((rfl | rfl) | hx)
    · exact hu
    · exact hv
    · exact hxs x hx

private theorem inputFits_header_packs {W u v ℓ ℓ' : ℕ} (hW : 0 < W)
    (hu : Fits W u) (hv : Fits W v) (hlen : Fits W (ℓ + ℓ' + 2))
    (x : Bits ℓ) (y : Bits ℓ') :
    InputFits W ([u, v] ++ pack W x ++ pack W y) := by
  rw [List.append_assoc]
  refine inputFits_header hu hv ?_ (hlen.of_le ?_)
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact RamKit.pack_fits x ha
    · exact RamKit.pack_fits y ha
  · rw [List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add (RamKit.length_pack_le hW x)
      (RamKit.length_pack_le hW y)) 2

/-- The number of bits in the database bounds the number of packed preprocessing input words
apart from the two-word header. -/
theorem prep_input_fits {n s W : ℕ} (P : PreprocessedPIRScheme n s) (b : Fin s)
    (hW : 0 < W) (hb : Fits W b.val) (hlen : Fits W (n + 2)) (x : Bits n) :
    InputFits W (prepInput P b W x) :=
  inputFits_header (hlen.of_le (Nat.le_add_right ..)) hb (fun _ ha => RamKit.pack_fits x ha)
    (hlen.of_le (Nat.add_le_add_right (RamKit.length_pack_le hW x) 2))

/-- Fitting the query and stored-string lengths, with the header, suffices for every packed
server input at that width. -/
theorem server_input_fits {n s W : ℕ} (P : PreprocessedPIRScheme n s) (b : Fin s)
    (hW : 0 < W) (hn : Fits W n) (hb : Fits W b.val)
    (hlen : Fits W (P.qlen b + P.dlen b + 2)) (a : Bits n × Bits (P.qlen b)) :
    InputFits W (serverInput P b W a) :=
  inputFits_header_packs hW hn hb hlen a.2 (P.prep b a.1)

/-- With no preprocessing, the packed server input instead uses the database length. -/
theorem server_db_input_fits {n s W : ℕ} (P : PreprocessedPIRScheme n s) (b : Fin s)
    (hW : 0 < W) (hb : Fits W b.val) (hlen : Fits W (P.qlen b + n + 2))
    (a : Bits n × Bits (P.qlen b)) :
    InputFits W (serverDBInput P b W a) :=
  inputFits_header_packs hW (hlen.of_le (by omega)) hb hlen a.2 a.1

end DesignPIR.Lib.TwoMain
