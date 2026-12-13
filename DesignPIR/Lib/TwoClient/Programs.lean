import DesignPIR.Lib.TwoClient.Projection
import DesignPIR.Lib.TwoClient.Sizes
import DesignPIR.Lib.RamKit.PackedLayout
import DesignPIR.Lib.TreeClient.Colex
import CslibFrontier.Computability.WordRAM.Copy

/-! The two fixed client message programs traverse the same capped dictionaries as the scheme. -/

namespace DesignPIR.Lib.TwoClient

open Cslib.WordRAM

def sizesBank : Fin 16 → Fin 48 := Fin.castLE (by decide)

/-- Read the database length and target from the first two input words. -/
def clientInputHeaderCode : Code Basis.standard 48 :=
  .seq (.op (.const 30 1)) <|
  .seq (.op (.load 0 30)) <|
  .seq (.op (.const 30 2)) (.op (.load 16 30))

/-- Read the common input header and compute the sizes. The target is in register 16. -/
def clientSetupCode : Code Basis.standard 48 :=
  .seq clientInputHeaderCode (clientSizesCode.rename sizesBank)

def projectBank : Fin 7 → Fin 48 := ![17, 18, 16, 22, 32, 33, 34]
def nextBank : Fin 10 → Fin 48 := ![17, 18, 19, 32, 33, 34, 35, 36, 37, 38]

def prepareTraversalCode : Code Basis.standard 48 :=
  .seq (.op (.const 18 0)) <|
  .seq (.op (.const 20 0)) <|
  .seq (.op (.copy 19 2)) <|
  .seq (.op (.const 30 1)) (.op (.store 17 19))

/-- Add the target word to the current table's start to form the selected index. -/
def selectTableBitCode : Code Basis.standard 48 :=
  .seq (recordProjectionCode.rename projectBank) (.op (.bin .add 22 20 22))

/-- Move the offset forward by one complete table. -/
def advanceTableOffsetCode : Code Basis.standard 48 :=
  .seq (.op (.bin .shiftLeft 23 30 18)) (.op (.bin .add 20 20 23))

/-- Advance the position array whenever more tables remain. -/
def continueTablesCode : Code Basis.standard 48 :=
  .branch (.lt 20 21) (TreeClient.nextColexCode.rename nextBank) (.op (.copy 20 20))

/-- One traversal step selects the bit, invokes the visitor and moves to the next table. -/
def traversalBody (visit : Code Basis.standard 48) : Code Basis.standard 48 :=
  .seq selectTableBitCode <| .seq visit <| .seq advanceTableOffsetCode continueTablesCode

/-- Traverse the full tables of a capped dictionary in size and colex order, starting with
the empty set. Register 17 is the scratch array base. Register 21 holds the total bits.
The visitor receives the selected bit index in register 22. -/
def traverseTablesCode (visit : Code Basis.standard 48) : Code Basis.standard 48 :=
  .seq prepareTraversalCode (.loop (.lt 20 21) (traversalBody visit))

def queryCopyBank : Fin 7 → Fin 48 := ![25, 26, 27, 32, 33, 34, 35]

def querySetupCode : Code Basis.standard 48 :=
  .seq (RamKit.packedWordCountCode 27 10 32 33 34) <|
  .seq (.op (.const 25 3)) <|
  .seq (.op (.bin .add 26 25 27)) <|
  .seq (.op (.bin .add 17 26 27)) <|
  .seq (.op (.copy 21 10)) (ArrayCopy.program.rename queryCopyBank)

def queryVisitCode : Code Basis.standard 48 :=
  .seq (RamKit.readBitCode 24 26 22 32 33 34) <|
  .seq (.op (.bin .xor 24 24 30)) (RamKit.writeBitCode 26 22 24 32 33 34 35 36)

def queryOutputCode : Code Basis.standard 48 :=
  .seq (.op (.const 29 2)) <|
  .seq (.op (.bin .add 31 27 27)) (.op (.store 29 31))

/-- Return the packed seed immediately after its input header, then append its translate.
The translation flips one bit per table in the full query dictionary. -/
def queryCode : Code Basis.standard 48 :=
  .seq clientSetupCode <|
  .seq querySetupCode <|
  .seq (traverseTablesCode queryVisitCode) queryOutputCode

/-- The fixed query program, with output list header at address 2. -/
def queryProgram : Program Basis.standard 48 := queryCode.program 29

def reconstructSetupCode : Code Basis.standard 48 :=
  .seq (RamKit.packedWordCountCode 27 10 32 33 34) <|
  .seq (RamKit.packedWordCountCode 28 11 32 33 34) <|
  .seq (.op (.const 25 3)) <|
  .seq (.op (.bin .add 25 25 27)) <|
  .seq (.op (.bin .add 26 25 28)) <|
  .seq (.op (.bin .add 17 26 28)) <|
  .seq (.op (.copy 21 11)) (.op (.const 24 0))

def reconstructVisitCode : Code Basis.standard 48 :=
  .seq (RamKit.readBitCode 37 25 22 32 33 34) <|
  .seq (RamKit.readBitCode 38 26 22 32 33 34) <|
  .seq (.op (.bin .xor 24 24 37)) (.op (.bin .xor 24 24 38))

def reconstructOutputCode : Code Basis.standard 48 :=
  .seq (.op (.const 29 2)) <|
  .seq (.op (.store 29 30)) <|
  .seq (.op (.const 31 3)) (.op (.store 31 24))

/-- For every table in the full answer dictionary, XOR the two selected entries into the
output bit. -/
def reconstructCode : Code Basis.standard 48 :=
  .seq clientSetupCode <|
  .seq reconstructSetupCode <|
  .seq (traverseTablesCode reconstructVisitCode) reconstructOutputCode

/-- The fixed reconstruction program, with output list header at address 2. -/
def reconstructProgram : Program Basis.standard 48 := reconstructCode.program 29

end DesignPIR.Lib.TwoClient
