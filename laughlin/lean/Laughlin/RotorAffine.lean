import Laughlin.RotorBack

/-! # A ratio for the inverse rotation based at an arbitrary spinor -/
noncomputable section
namespace Laughlin.Sphere.Rotor
open MeasureTheory Complex Filter
open scoped ComplexConjugate Topology
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a x y : X} {u t : ℝ} {p z : ℂ} (Q : Rotor t)

def cross (B : Axes μ d R) (a x : X) (u : ℝ) :=
  Q.last u (h d a x) (B.v a x) * h d a x - Q.first u (h d a x) (B.v a x) * B.v a x

def along (B : Axes μ d R) (a x : X) (u : ℝ) :=
  h d a x * (Q.c₄ u*h d a x - Q.c₂ u*B.v a x) +
  conj (B.v a x) * (Q.c₁ u*B.v a x - Q.c₃ u*h d a x)

def ratio (B : Axes μ d R) (a x : X) (u : ℝ) :=
  -Q.cross B a x u / Q.along B a x u

theorem cross_zero (B : Axes μ d R) (a x : X) : Q.cross B a x t = 0 := by
  rw [cross,first,last,Q.id₁,Q.id₂,Q.id₃,Q.id₄]
  ring

theorem along_one (B : Axes μ d R) (a x : X) : Q.along B a x t = 1 := by
  simp only [along,Q.id₁,Q.id₂,Q.id₃,Q.id₄,one_mul,zero_mul,sub_zero]
  have hh := B.unitSpin a x
  simp only [Complex.sq_norm] at hh
  conv_lhs =>
    arg 1
    arg 2
    rw [show h d a x = conj (h d a x) from (conj_ofReal _).symm]
  rw [mul_conj,mul_comm (conj _),mul_conj,← ofReal_add,hh,ofReal_one]

theorem zero (B : Axes μ d R) (a x : X) : Q.ratio B a x t = 0 := by
  rw [ratio,Q.cross_zero,neg_zero,zero_div]

theorem coordinates (hy : Q.carries B a u y x) :
    wedge d B.v a y x * Q.along B a x u = -Q.cross B a x u * dot d B.v a x y := by
  unfold carries first last at hy
  unfold wedge dot along cross first last
  linear_combination -(h d a x*h d a x + conj (B.v a x)*B.v a x) * hy

theorem ratio_of_carries (hy : Q.carries B a u y x) (hn : Q.along B a x u ≠ 0) :
    wedge d B.v a y x = Q.ratio B a x u * dot d B.v a x y := by
  rw [ratio,div_mul_eq_mul_div,eq_div_iff hn]
  exact Q.coordinates hy

end Laughlin.Sphere.Rotor
