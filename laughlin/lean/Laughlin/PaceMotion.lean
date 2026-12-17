import Laughlin.Pace

/-!
# Changing the speed along a parallel frame

The Hamiltonian is just evaluated at the new position. It has no speed
factor. Both the first tangent and the reduced vector gain this factor.
-/
noncomputable section
namespace Laughlin.Dynamics
open Set Real
open scoped RealInnerProductSpace
variable {f g : ℝ → ℝ} {D B A T t : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Motion

def timed (U : Motion E) (h : Timing f) : Motion E where
  V := U.V
  J := U.J
  iso := U.iso
  square := U.square
  H := U.H ∘ f
  dH := fun s ↦ deriv f s • U.dH (f s)
  ddH := fun s ↦ deriv f s • deriv f s • U.ddH (f s) + deriv (deriv f) s • U.dH (f s)
  comm s := U.comm (f s)
  skew s := U.skew (f s)
  w := U.w ∘ f
  dw := fun s ↦ deriv f s • U.dw (f s)
  ddw := fun s ↦ deriv f s • deriv f s • U.ddw (f s) + deriv (deriv f) s • U.dw (f s)
  h := fun s ↦ deriv f s • U.h (f s)
  dh := fun s ↦ deriv f s • deriv f s • U.dh (f s) + deriv (deriv f) s • U.h (f s)
  d₁ s := (U.d₁ _).scomp s (h.d₁ s)
  d₂ s := (h.d₂ s).smul ((U.d₂ _).scomp s (h.d₁ s))
  d₃ s := (U.d₃ _).scomp s (h.d₁ s)
  d₄ s := (h.d₂ s).smul ((U.d₄ _).scomp s (h.d₁ s))
  d₅ s := (h.d₂ s).smul ((U.d₅ _).scomp s (h.d₁ s))
  ground s := U.ground (f s)
  reduced s := by rw [Function.comp_apply,map_smul,U.reduced]
  unit s := U.unit (f s)
  parallel s := by rw [Function.comp_apply,real_inner_smul_right,U.parallel,mul_zero]
  parallelI s := by rw [Function.comp_apply,real_inner_smul_right,U.parallelI,mul_zero]
  perp s := by rw [Function.comp_apply,real_inner_smul_right,U.perp,mul_zero]
  perpI s := by rw [Function.comp_apply,real_inner_smul_right,U.perpI,mul_zero]
  mem s := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := U.mem (f s)
    exact ⟨U.V.smul_mem _ h₁,U.V.add_mem (U.V.smul_mem _ (U.V.smul_mem _ h₂))
      (U.V.smul_mem _ h₁),U.V.smul_mem _ h₃,
      U.V.add_mem (U.V.smul_mem _ (U.V.smul_mem _ h₄)) (U.V.smul_mem _ h₃)⟩

end Motion
end Laughlin.Dynamics
