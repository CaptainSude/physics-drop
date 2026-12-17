import Laughlin.Absorption

/-! # Projecting a smooth state in the full microscopic model -/
noncomputable section
open MeasureTheory Real Finset
namespace Laughlin.Motion
open Tracer Jets

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {m N : ℕ} {ℓ K R D g S U E ε : ℝ} {W : Config X m → ℝ}

/-- Values of the off-line squared mass S, line energy U and total
energy E for a smooth state. All three are read as integrals in a
local orthonormal trivialization. We require the magnetic identity
and the usual radial integration by parts for each tracer pair. -/
structure Trial (μ : Measure X) (d : X → X → ℝ) (N : ℕ)
    (ℓ K R g : ℝ) (W : Config X m → ℝ) (S U E : ℝ) where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℂ V]
  [real : NormedSpace ℝ V]
  [tower : IsScalarTower ℝ ℂ V]
  F : Field μ d m N ℓ W V
  p : Config X m → ℝ
  nn : ∀ x, 0 ≤ p x
  int : Integrable p (configMeasure μ m)
  electrons : Electrons μ d N K R ℓ m (fun x ↦ ‖F.χ x‖^2) p
  v : Fin m → Fin m → Config X m → ℝ
  divergence : Tubes μ d (fun x ↦ ‖F.χ x‖^2) F.g v
  mass : S = F.mass
  projected : U = F.projected
  total : E = F.total + g * ∫ x, p x ∂configMeasure μ m

attribute [local instance] Trial.normed Trial.inner Trial.real Trial.tower
attribute [local instance] Electrons.normed Electrons.inner Electrons.finite Electrons.out Electrons.outSpace

namespace Trial
variable (T : Trial μ d N ℓ K R g W S U E) (H : Weight d m N ℓ D W)
  (hg : 0 < g) (h : Regime m D N g ε)
include H hg h

theorem balance :
    Balance m K R D ℓ N g ε T.F.total (∫ x, T.p x ∂configMeasure μ m) E S U T.F.grad := by
  have he := h.positive
  have G := T.electrons.bundle.geometry
  refine ⟨by exact_mod_cast H.electrons,H.magnetic,hg,T.F.total_nn,integral_nonneg T.nn,
    T.total,T.mass.symm ▸ T.F.mass_nn,?_,?_,?_⟩
  · exact (T.F.grad_bound G H).trans_eq (by simp only [T.mass])
  · simpa only [T.projected,T.mass] using T.F.line_bound G H he
  have hp : 0 ≤ softCost m K R / ε^loss m := div_nonneg (soft_nn ..) (pow_pos he _).le
  have ht := T.divergence.mass G (mul_pos he H.positive) (portion_pos m)
    (fun x ↦ sq_nonneg _) T.F.nn (fun x ↦ mul_nonneg hp (T.nn x)) T.F.mass_int T.F.grad_int
    (T.int.const_mul _) (fun _ ↦ T.electrons.away he h.unit)
  rw [integral_const_mul] at ht
  simpa only [T.mass,Field.mass,Field.grad] using ht

include T in
theorem reduce :
    N*S ≤ massCost m K R * ε^2 * E ∧ U ≤ (1+trialCost m K R D*ε)*E :=
  ⟨(T.balance H hg h).off h,(T.balance H hg h).projected h⟩

end Trial
end Laughlin.Motion

