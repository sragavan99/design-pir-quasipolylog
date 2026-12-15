import DesignPIR.Lib.RTimingFacts.SmallTree
import DesignPIR.Lib.RTreeTime.TimedFamily

/-! The admissible dense branch of the prescribed family. -/

namespace DesignPIR.Lib.RTreeTime

open RTimingFacts

/-- Use the supplied tuple of admissible designs in the dense tree at a finite input size. -/
noncomputable def denseTreeConstructor : SmallTreeConstructor where
  scheme := fun {n t} => smallTreeScheme n t
  layout := fun {n t} => smallTreeLayout n t
  follows := fun {n t} => smallTreeScheme_follows n t
  correct := fun {n t} => smallTreeScheme_correct n t
  privateAgainst := fun {n t} => smallTreeScheme_tPrivate n t
  stored_pos := fun {n t} => smallTreeScheme_storage_pos n t

end DesignPIR.Lib.RTreeTime
