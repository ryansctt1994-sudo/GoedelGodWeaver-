import NinePoint.Main
/- Control for `leanchecker`: this file adds a false theorem with the kernel check switched off. `lean` accepts it
   and `#print axioms` shows nothing wrong, but `leanchecker` must reject the compiled file. -/
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM (addDecl (Declaration.thmDecl
  { name := `Nine.bogus, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }))
theorem contradiction_from_bogus : False := Nine.bogus
#print axioms contradiction_from_bogus
