import DesignPIR.Defs.Cds

/-! Restriction of CDS protocols along local input maps. -/

namespace DesignPIR.Lib.CdsIndex

variable {Party : Type} [Fintype Party] {Input Output : Party → Type}

/-- Run a protocol on locally transformed inputs, with the original seeds and lengths. -/
def reinput (P : CDSProtocol Output) (mapInput : (j : Party) → Input j → Output j) :
    CDSProtocol Input where
  Seed := P.Seed
  len := P.len
  send j x := P.send j (mapInput j x)
  referee x := P.referee (fun j => mapInput j (x j))

/-- Correctness is inherited under local input transformations. -/
theorem reinput_correct (P : CDSProtocol Output) (mapInput : (j : Party) → Input j → Output j)
    {f : ((j : Party) → Output j) → F2} {g : ((j : Party) → Input j) → F2}
    (hfg : ∀ x, f (fun j => mapInput j (x j)) = g x) (hP : P.Correct f) :
    (reinput P mapInput).Correct g := by
  intro x hx σ ρ
  exact hP (fun j => mapInput j (x j)) ((hfg x).trans hx) σ ρ

/-- The entire transcript law is inherited under local input transformations. -/
theorem reinput_private (P : CDSProtocol Output) (mapInput : (j : Party) → Input j → Output j)
    {f : ((j : Party) → Output j) → F2} {g : ((j : Party) → Input j) → F2}
    (hfg : ∀ x, f (fun j => mapInput j (x j)) = g x) (hP : P.Private f) :
    (reinput P mapInput).Private g := by
  intro x hx m
  exact hP (fun j => mapInput j (x j)) ((hfg x).trans hx) m

end DesignPIR.Lib.CdsIndex
