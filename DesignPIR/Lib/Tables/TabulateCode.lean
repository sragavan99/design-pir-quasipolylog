import CslibFrontier.Computability.WordRAM.Notation

/-! # Structured partial summation for table contraction -/

namespace DesignPIR.Lib.Tables

open Cslib.WordRAM

namespace TabulateReg

-- Parameters and base addresses supplied by the caller.
abbrev degree : Fin 32 := 0
abbrev alphabet : Fin 32 := 1
abbrev summaryWidth : Fin 32 := 2
abbrev arrayBase : Fin 32 := 3
abbrev factorBase : Fin 32 := 4
abbrev outputBase : Fin 32 := 5
abbrev scratchBase : Fin 32 := 6

-- Persistent loop data.
abbrev wordSize : Fin 32 := 7
abbrev summaryCount : Fin 32 := 8
abbrev resultCount : Fin 32 := 9
abbrev factorWords : Fin 32 := 10
abbrev source : Fin 32 := 11
abbrev dest : Fin 32 := 12
abbrev stage : Fin 32 := 13
abbrev stride : Fin 32 := 14
abbrev count : Fin 32 := 15
abbrev factor : Fin 32 := 16
abbrev entry : Fin 32 := 17
abbrev letter : Fin 32 := 18
abbrev acc : Fin 32 := 19

-- Per-entry and temporary data.
abbrev nextStride : Fin 32 := 20
abbrev low : Fin 32 := 21
abbrev high : Fin 32 := 22
abbrev row : Fin 32 := 23
abbrev addr : Fin 32 := 24
abbrev shift : Fin 32 := 25
abbrev bit : Fin 32 := 26
abbrev term : Fin 32 := 27
abbrev temp : Fin 32 := 28
abbrev one : Fin 32 := 29
abbrev two : Fin 32 := 30
abbrev zero : Fin 32 := 31

end TabulateReg

open TabulateReg

/-- One step of the input-array length computation. -/
def tabulatePowerStep : Code Basis.standard 32 :=
  ram[count ← count * alphabet; stage ← stage + one]

/-- Read one packed input bit and place it in the first scratch array. -/
def tabulateUnpackStep : Code Basis.standard 32 :=
  ram[
    addr ← entry / wordSize; shift ← entry % wordSize; addr ← arrayBase + addr;
    bit ← *addr; bit ← bit >>> shift; bit ← bit % two;
    addr ← scratchBase + entry; *addr ← bit; entry ← entry + one
  ]

/-- Accumulate one letter's contribution to the current output entry. -/
def tabulateLetterStep : Code Basis.standard 32 :=
  ram[
    addr ← high + letter; addr ← addr * stride; addr ← addr + low; addr ← source + addr;
    term ← *addr;
    temp ← row + letter; addr ← temp / wordSize; shift ← temp % wordSize;
    addr ← factor + addr; bit ← *addr; bit ← bit >>> shift; bit ← bit % two;
    term ← term * bit; acc ← acc + term; acc ← acc % two; letter ← letter + one
  ]

/-- Sum all contributions to one entry in the next stage array. -/
def tabulateEntryStep : Code Basis.standard 32 :=
  ram[
    low ← entry % stride; high ← entry / nextStride; high ← high * alphabet;
    row ← entry / stride; row ← row % summaryCount; row ← row * alphabet;
    acc ← #0; letter ← #0;
    while letter < alphabet do [⟪tabulateLetterStep⟫];
    addr ← dest + entry; *addr ← acc; entry ← entry + one
  ]

/-- Contract the next alphabet coordinate, then swap the two scratch arrays. -/
def tabulateStageStep : Code Basis.standard 32 :=
  ram[
    nextStride ← stride * summaryCount;
    count ← count / alphabet; count ← count * summaryCount;
    entry ← #0;
    while entry < count do [⟪tabulateEntryStep⟫];
    temp ← source; source ← dest; dest ← temp; stride ← nextStride;
    factor ← factor + factorWords; stage ← stage + one
  ]

/-- Append one result bit to the current packed word. The first bit initializes the word. -/
def tabulatePackStep : Code Basis.standard 32 :=
  ram[
    addr ← source + entry; bit ← *addr;
    shift ← entry % wordSize; bit ← bit <<< shift;
    addr ← entry / wordSize; addr ← outputBase + addr;
    if shift = zero then [acc ← #0] else [acc ← *addr];
    acc ← acc + bit; *addr ← acc; entry ← entry + one
  ]

/-- Contract a packed array with a sequence of packed factor tables. Registers 0 to 6
hold the number of coordinates, alphabet size, summary width, the base addresses of
the input array and factor tables, the output base address, and the scratch base
address. Factor tables and output begin at word boundaries. The two scratch arrays
each have one word per result bit. -/
def tabulateCode : Code Basis.standard 32 :=
  ram[
    one ← #1; two ← #2; zero ← #0; wordSize ← width%;
    summaryCount ← one <<< summaryWidth;
    resultCount ← summaryWidth * degree; resultCount ← one <<< resultCount;
    factorWords ← summaryCount * alphabet; factorWords ← factorWords - one;
    factorWords ← factorWords / wordSize; factorWords ← factorWords + one;
    count ← #1; stage ← #0;
    while stage < degree do [⟪tabulatePowerStep⟫];
    entry ← #0;
    while entry < count do [⟪tabulateUnpackStep⟫];
    source ← scratchBase; dest ← scratchBase + resultCount;
    stage ← #0; stride ← #1; factor ← factorBase;
    while stage < degree do [⟪tabulateStageStep⟫];
    entry ← #0;
    while entry < resultCount do [⟪tabulatePackStep⟫]
  ]

end DesignPIR.Lib.Tables
