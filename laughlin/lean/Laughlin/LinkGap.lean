import Laughlin.LinkOperator
import OAI.Analysis.LaughlinFock.Main

/-!
# The unpinned gap, from the checked Fock-space theorem

The integer cutoff, the two presentations of the Hamiltonian and the
quadratic form are translated in LinkOperator. The constant is the same
rational number in both libraries. We use the bound at γ = 1/25.
-/
noncomputable section
namespace Laughlin.Occupied.Source

/-- The full range of gap constants, in occupation-space notation. -/
theorem verified : unperturbed := by
  intro γ hγ hstar
  exact Link.from_integer_cutoff (OAI.LaughlinFock.thm_fock γ hγ hstar)

/-- The eventual gap needed by the pinned-system argument. -/
theorem bulk : BulkGap := bulk_of_unperturbed verified

end Laughlin.Occupied.Source
