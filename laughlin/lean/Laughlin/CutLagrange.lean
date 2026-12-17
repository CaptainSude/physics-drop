import Laughlin.CutEvaluation

/-! # Centered polynomial coordinates and interpolation at the antipode -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Polynomial Axis
variable {S : ℝ} {p : ℂ[X]} {r : Pair} {A : Fin m → X}

def recipro (q : ℕ) (x) := h d o x / ((√(2*(q:ℝ)):ℂ) * B.v o x)

theorem rec_mass_at (hq : 0 < q) (hx : 0 < d o x) :
    ‖recipro B o q x‖ * (√(2*(q:ℝ)) * d o x) = √(1 - d o x ^ 2) := by
  rw [recipro,norm_div,norm_mul,B.norm,Complex.norm_of_nonneg (sqrt_nonneg _),
    div_mul_cancel₀ _ (by positivity),Axes.h_norm]
  rfl

theorem center_value (hp : p.natDegree ≤ q) :
    form (vector q S p) (Transport.Orbital.ray B o o) = p.coeff 0 := by
  rw [scaled hp _ (show Transport.Orbital.ray B o o false ≠ 0 by
    simp [Transport.Orbital.ray,B.center_h])]
  simp [coord,Transport.Orbital.ray,B.center_h,coeff_zero_eq_eval_zero]

theorem test_zero (hq : 0 < q) (hx : 0 < d o x) (hp : p.natDegree < q)
    (hf : Jets.factor 1 (recipro B o q x) ∣ p) :
    form (vector q (2*q) p) (Transport.Orbital.ray B o x) = 0 := by
  by_cases he : h d o x = 0
  · exact pole_zero hp he _
  have hv : B.v o x ≠ 0 := norm_ne_zero_iff.mp (by rw [B.norm]; exact hx.ne')
  have hn : (√(2*(q:ℝ)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [scaled hp.le _ (show Transport.Orbital.ray B o x false ≠ 0 from he)]
  obtain ⟨w,rfl⟩ := hf
  simp only [Jets.factor,eval_mul,eval_sub,eval_C,eval_X,Complex.ofReal_one,recipro,coord,
    Transport.Orbital.ray,↓reduceIte,Bool.false_eq_true]
  field_simp
  ring

end Laughlin.Occupied.Cut
