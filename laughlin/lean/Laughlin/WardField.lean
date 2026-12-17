import Laughlin.WardTriple

/-! # Linear combinations of Cauchy fields -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

def kernel (z y : ℂ) := (z-y)⁻¹
def field (μ : Measure ℂ) (z : ℂ) (ρ : ℂ → ℝ) :=
  ∫ y, (ρ y:ℂ)*kernel z y ∂μ

def FiniteAt (μ : Measure ℂ) (z : ℂ) (ρ : ℂ → ℝ) :=
  Integrable (fun y ↦ (ρ y:ℂ)*kernel z y) μ

namespace FiniteAt
variable (J : FiniteAt μ z f) (K : FiniteAt μ z g₀)
include J

theorem scale (a : ℝ) : FiniteAt μ z (fun y ↦ a*f y) := by
  simp only [FiniteAt,Complex.ofReal_mul,mul_assoc]
  exact Integrable.const_mul J _

omit J in
theorem scaled (a : ℝ) :
    field μ z (fun y ↦ a*f y) = (a:ℂ)*field μ z f := by
  simp only [field,Complex.ofReal_mul,mul_assoc,integral_const_mul]

include K
theorem sub : FiniteAt μ z (fun y ↦ f y-g₀ y) := by
  simp only [FiniteAt,Complex.ofReal_sub,sub_mul]
  exact Integrable.sub J K

theorem difference : field μ z (fun y ↦ f y-g₀ y) = field μ z f - field μ z g₀ := by
  simp only [field,Complex.ofReal_sub,sub_mul,integral_sub J K]

theorem combination (a b : ℝ) :
    field μ z (fun y ↦ a*f y-b*g₀ y) = (a:ℂ)*field μ z f - (b:ℂ)*field μ z g₀ := by
  rw [(J.scale a).difference (K.scale b),scaled,scaled]

theorem excess (a : ℝ) :
    field μ z (fun y ↦ f y-a*g₀ y) = field μ z f - (a:ℂ)*field μ z g₀ := by
  rw [J.difference (K.scale a),scaled]

end FiniteAt

theorem Ward.linear (hu : FiniteAt μ z f) (hv : FiniteAt μ z g₀)
    (hx : FiniteAt μ z χ) (hy : FiniteAt μ z ρ) (a x b : ℝ) :
    field μ z (fun y ↦ residual a x (ρ y) b (χ y) (g₀ y) (f y)) =
      (x:ℂ)*field μ z f - (b:ℂ)*field μ z g₀ -
        (x:ℂ)^2*field μ z (fun y ↦ χ y-a*ρ y) := by
  unfold residual
  rw [((hu.scale x).sub (hv.scale b)).excess (hx.sub (hy.scale a)) (x^2),
    hu.combination hv,Complex.ofReal_pow]

end Laughlin.Plane

