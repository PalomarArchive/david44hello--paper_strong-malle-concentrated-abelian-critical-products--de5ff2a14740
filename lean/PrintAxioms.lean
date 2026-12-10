/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/

module

import RegistrySolution

/-!
# Headline theorem check and kernel dependency printout

Run `lake env lean PrintAxioms.lean` from `lean/` to inspect the exact type and kernel
dependencies of the compared theorem in `RegistrySolution.lean`.
-/

#check @StrongMalleRegistry.critical_mixed_minimizers
#print axioms StrongMalleRegistry.critical_mixed_minimizers
