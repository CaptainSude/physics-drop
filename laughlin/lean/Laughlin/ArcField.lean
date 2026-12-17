import Laughlin.ArcBounds
import Laughlin.TensorFields

/-! # Derivatives of the creation and annihilation fields along a general curve -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}
open Chart Braid MeasureTheory Complex
variable {a b : ℝ → Pair} {t : ℝ} {p : ℝ → ℂ} {j : WithTop ℕ∞}
open Set
variable {B C : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Rates (F : ℝ → Op E) (B C : ℝ) : Prop where
  once : Differentiable ℝ F
  twice : Differentiable ℝ (deriv F)
  speed : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv F t‖ ≤ B
  accel : ∀ t ∈ Icc (0:ℝ) 1, ‖deriv (deriv F) t‖ ≤ C

variable {U : Spin.Fields q E} (h : contraction U) (ha : ContDiff ℝ 2 a)
  (hu : ∀ t, br (a t) (a t) = 1) (hv : ∀ t, br (a t) (deriv a t) = 0) (hb : Budget a B)

def path (U : Spin.Fields q E) (a : ℝ → Pair) (t : ℝ) := U (ground q (a t))

include h hu in
theorem bound (t : ℝ) : ‖path U a t‖ ≤ 1 := by
  have hm := mass (hu t) q
  rw [Occupied.inner_sq,Complex.ofReal_eq_one] at hm
  exact le_of_sq_le_sq (by rw [one_pow]; exact (h _).trans_eq hm) zero_le_one

include h ha hu hv hb in
theorem rates : Rates (path U a) (B*√q) (2*B*q) := by
  have hd (t) : HasDerivAt (path U a) (U (tangent (a t) (deriv a t) q)) t :=
    U.hasFDerivAt.comp_hasDerivAt t (velocity (d₁ ha t) _)
  have he (t) := U.hasFDerivAt.comp_hasDerivAt t
    (acceleration (d₁ ha t) (d₂ ha t) q)
  have hf : deriv (path U a) = fun t ↦ U (tangent (a t) (deriv a t) q) :=
    funext fun t ↦ (hd t).deriv
  have hB := zero_lt_one.trans_le hb.large
  refine ⟨fun t ↦ (hd t).differentiableAt,?_,?_,?_⟩
  · rw [hf]
    exact fun t ↦ (he t).differentiableAt
  · intro t ht
    rw [hf]
    exact le_of_sq_le_sq ((h _).trans (first_bound (hu t) (hv t) hb.large
      (hb.first t ht) q)) (by positivity)
  intro t ht
  rw [hf]
  have e : deriv (fun s ↦ U (tangent (a s) (deriv a s) q)) t =
      U (bend (a t) (deriv a t) (deriv (deriv a) t) q) := (he t).deriv
  rw [e]
  exact le_of_sq_le_sq ((h _).trans (second_bound (hu t) (hv t) hb.large
    (hb.first t ht) (hb.second t ht) (hb.cross t ht) q)) (by positivity)

end Laughlin.Spin.Arc
