import DesignPIR.Lib.RAddr.RootWorkspace
import DesignPIR.Lib.SummariesAlt.ReadNodeBounded

/-! Store the low and high words of a root's lowering rows in their two intervals. -/

namespace DesignPIR.Lib.RAddr

open Cslib.WordRAM Summaries
open private bound_writeRegisters from DesignPIR.Lib.SummariesAlt.ReadNodeBounded

theorem twoWordValue_low {W lo hi : ℕ} (hlo : Fits W lo) :
    twoWordValue W lo hi % 2 ^ W = lo := by
  rw [twoWordValue_eq_add hlo, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]

theorem twoWordValue_high {W lo hi : ℕ} (hlo : Fits W lo) :
    twoWordValue W lo hi / 2 ^ W = hi := by
  rw [twoWordValue_eq_add hlo, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo,
    Nat.zero_add]

/-- The prefix of each physical five-word record matches the old workspace. -/
def wideLoweringLowWords (W : ℕ) (row : DecodedLowering) : List ℕ :=
  row.words.map (· % 2 ^ W)

/-- The separate three-word record holds the high words in the same mask order. -/
def wideLoweringHighWords (W : ℕ) (row : DecodedLowering) : List ℕ :=
  [row.current / 2 ^ W, row.next / 2 ^ W, row.subset / 2 ^ W]

theorem wideLoweringLowWords_length (W : ℕ) (rows : List DecodedLowering) :
    (rows.flatMap (wideLoweringLowWords W)).length = 5 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [List.flatMap_cons, wideLoweringLowWords, DecodedLowering.words,
      ih, Nat.mul_succ, Nat.add_comm]; omega

theorem wideLoweringHighWords_length (W : ℕ) (rows : List DecodedLowering) :
    (rows.flatMap (wideLoweringHighWords W)).length = 3 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simp [List.flatMap_cons, wideLoweringHighWords, ih, Nat.mul_succ, Nat.add_comm]; omega

theorem wideStoreRegisters_bounded {r W L : ℕ} (cursor one : Fin r) (sources : List (Fin r))
    (x : Data r) (hne : cursor ≠ one) (hone : x.regs one = 1) (hsrc : cursor ∉ sources)
    (hfit : Fits W (x.regs cursor + sources.length)) (hbound : x.regs cursor + sources.length ≤ L) :
    ∃ y, ExecBounded W L (storeRegistersCode cursor one sources) x y (2 * sources.length + 1) ∧
      y.regs cursor = x.regs cursor + sources.length ∧
      (∀ i, i ≠ cursor → y.regs i = x.regs i) ∧
      Block.HoldsList (x.regs cursor) (sources.map x.regs) y.mem ∧
      ∀ p, p < x.regs cursor ∨ x.regs cursor + sources.length ≤ p → y.mem p = x.mem p := by
  obtain ⟨y, hy, hcursor, hregs, hwords, hmem⟩ :=
    storeRegistersCode_exec cursor one sources x hne.symm hone (fun _ hi he => hsrc (he ▸ hi)) hfit
  exact ⟨y, (bound_writeRegisters cursor one sources hy hone hne.symm hbound).1.within,
    hcursor, hregs, hwords, hmem⟩

end DesignPIR.Lib.RAddr
