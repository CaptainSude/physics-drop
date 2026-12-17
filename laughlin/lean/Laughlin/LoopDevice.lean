import Laughlin.LoopReadout
import Laughlin.LoopCompare

/-! # Reading the complex solution from a ground-state motion -/
noncomputable section
namespace Laughlin.Occupied.Lab
open Chart MeasureTheory Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
variable {N n m q k : ℕ} {z v : ℝ → Config m} {r b T : ℝ} {a c : ℂ}
variable {w : Space (q+1)} {x : Config m}
open Dynamics

theorem on_device (U : Motion (Space (q+1))) (ht : 0 < T) (hJ : U.J = J _)
    (he : ∀ t x, U.H t x = hamiltonian q (z t) x)
    (hc : U.w 0 ∈ sector _ N)
    (hl : ∀ v ∈ sector _ N, hamiltonian q (z 0) v = 0 → ∃ c : ℂ, v = c • U.w 0) :
    recordAt N q z T a ↔ a = Dynamics.overlap (U.w 0) (U.J (U.w 0)) ((U.evolution ht).u 1) := by
  have h₀ : hamiltonian q (z 0) (U.w 0) = 0 := (he 0 _).symm.trans (U.ground 0)
  rw [exact_record (U.unit _) hc h₀ hl,hJ,Lab.overlap]
  have hd t x : -(T • U.J (U.H t x)) =
      (-Complex.I * T) • hamiltonian q (z t) x := by
    rw [hJ,he,generator]
  constructor
  · rintro ⟨u,hu,hd',ha⟩
    let V : U.Evolution T := ⟨ht,u,hu,fun t hs ↦ by rw [hd]; exact hd' t hs⟩
    have hx : u 1 = (U.evolution ht).u 1 :=
      U.solution_unique V (U.evolution ht) ⟨zero_le_one,le_rfl⟩
    rw [ha,hx]
  intro ha
  exact ⟨_,(U.evolution ht).init,fun t hs ↦ by
    rw [← hd]; exact (U.evolution ht).schrodinger t hs,ha⟩

end Laughlin.Occupied.Lab
