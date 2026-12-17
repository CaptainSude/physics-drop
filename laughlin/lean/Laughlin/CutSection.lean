import Laughlin.CutLagrange

/-! # Interpolation sections in common one-body coordinates -/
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

structure Aligned (B : Axes μ d R) (o y : X) where
  T : Turn
  phase : X → ℂ
  unit : ∀ x, ‖phase x‖ = 1
  chart : ∀ x, T.f (Transport.Orbital.ray B y x) = phase x • Transport.Orbital.ray B o x

def align (y : X) : Aligned B o y := by
  classical
  exact Classical.choice (by
    obtain ⟨C,hC⟩ := Turn.repole B o y
    choose c hc he using hC
    exact ⟨⟨C,c,hc,he⟩⟩)

variable {B o} (F : Aligned B o y)

def sectionAt (q : ℕ) (p : ℂ[X]) : OneBody (q+1) :=
  flip (conj (F.phase y ^ q) • (F.T.power q).act (vector q (2*q) p))

theorem section_norm (q : ℕ) (p : ℂ[X]) :
    ‖sectionAt F q p‖ = Jets.size q (2*q) p := by
  apply (sq_eq_sq₀ (norm_nonneg _) (size_nn ..)).mp
  rw [sectionAt,flip_norm,size_sq (scale_ge q),← plane_norm (2*q) (by positivity)]
  simp only [Pi.smul_apply,smul_eq_mul,norm_mul,RCLike.norm_conj,norm_pow,F.unit,
    one_pow,one_mul]
  apply Complex.ofReal_injective
  rw [← dot_square,← dot_square,metric]

theorem scale_arg (v : Fin (q+1) → ℂ) (r : Pair) (z : ℂ) :
    form v (z • r) = z^q * form v r := by
  simp only [form,curve_smul,Occupied.dot,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem section_eval (q : ℕ) (A : Fin m → X) (i) (p : ℂ[X]) :
    F.phase (A i)^q * readAt B o q A (sectionAt F q p) i =
      F.phase y^q * form (vector q (2*q) p) (Transport.Orbital.ray B y (A i)) := by
  rw [sectionAt,reading,rays,← scale_arg,← F.chart,scale_form,transport_form]

theorem phase_ne (x) : F.phase x^q ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [F.unit]; norm_num))

end Laughlin.Occupied.Cut
