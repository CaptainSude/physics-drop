import Laughlin.WardMass

/-! # Bounding the residual in the cross-multiplied equation -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

theorem mass_difference (h : Integrable f μ) (l : Integrable g₀ μ)
    (hf : (∫ y, |f y| ∂μ) ≤ P.B+P.B) (hg : (∫ y, |g₀ y| ∂μ) ≤ P.B+P.B) :
    (∫ y, |f y-g₀ y| ∂μ) ≤ P.B^2 := by
  apply (integral_mono (h.sub l).abs (h.abs.add l.abs) (fun y ↦ abs_sub ..)).trans
  simp only [Pi.add_apply,integral_add h.abs l.abs]
  nlinarith only [hf,hg,P.high]

namespace Ward
variable {R : Reader P}
variable (ma : Mass P μ ρ) (mb : Mass P μ χ) (mc : Mass P μ g₀) (md : Mass P μ f)
  (ha : |a| ≤ 1) (hx : |x| ≤ 1) (hb : |b| ≤ 1)
include ma mb mc md ha hx hb

theorem residual_mass :
    let R y := residual a x (ρ y) b (χ y) (g₀ y) (f y)
    Integrable R μ ∧ (∫ y, |R y| ∂μ) ≤ P.B^2 := by
  have hh : |x^2| ≤ 1 := by rw [sq,abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hx
  have hh' : |x^2*a| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hh (abs_nonneg _) ha
  have hu := md.scale hx
  have hv := mc.scale hb
  have hj := mb.scale hh
  have hk := ma.scale hh'
  have he (y) : residual a x (ρ y) b (χ y) (g₀ y) (f y) =
      (x*f y-b*g₀ y) - (x^2*χ y-x^2*a*ρ y) := by unfold residual; ring
  simp only [he]
  have h₁ : Integrable (fun y ↦ x*f y-b*g₀ y) μ := hu.finite.sub hv.finite
  have h₂ : Integrable (fun y ↦ x^2*χ y-x^2*a*ρ y) μ := hj.finite.sub hk.finite
  exact ⟨h₁.sub h₂,mass_difference h₁ h₂ (hu.sub hv) (hj.sub hk)⟩

theorem integrated (V : Area P μ) (hu : FiniteAt μ z f) (hv : FiniteAt μ z g₀)
    (hi : FiniteAt μ z χ) (hj : FiniteAt μ z ρ)
    (h : R.scan a x b) (h₁ : ∀ y, |ρ y| ≤ 1) (h₂ : ∀ y, |g₀ y| ≤ 1)
    (ht : ∀ y, Split R a x (ρ y) (χ y) (g₀ y) (f y)) :
    Tiny P 13 ((x:ℂ)*field μ z f - (b:ℂ)*field μ z g₀ -
        (x:ℂ)^2*field μ z (fun y ↦ χ y-a*ρ y)) := by
  obtain ⟨h₃,h₄⟩ := residual_mass ma mb mc md ha hx hb
  rw [← linear hu hv hi hj]
  exact small_field V h₃ (((hu.scale x).sub (hv.scale b)).sub
    ((hi.sub (hj.scale a)).scale (x^2))) h₄
      (fun y ↦ triple hx (h₁ y) hb (h₂ y) h (ht y))

end Ward
end Laughlin.Plane
