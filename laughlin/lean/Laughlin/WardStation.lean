import Laughlin.WardEquation

/-! # The conditional field on the positive-density set -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {f g₀ h₀ ρ χ : ℂ → ℝ}

namespace Ward

/-- Fix the list of tested electrons. The functions ρ and χ are the
ordinary density and the joint density with the fixed list adjoined.
K is the elementary field of the fixed points. -/
structure Cloud (P : Precision) (μ : Measure ℂ) where
  a : ℝ
  ρ : ℂ → ℝ
  χ : ℂ → ℝ
  K : ℂ → ℂ
  bound : |a| ≤ 1
  single : ∀ y, |ρ y| ≤ 1
  joint : ∀ y, |χ y| ≤ 1
  first : Mass P μ ρ
  second : Mass P μ χ
  area : Area P μ
  regular : ∀ z, FiniteAt μ z ρ
  paired : ∀ z, FiniteAt μ z χ

namespace Cloud
variable (T : Cloud P μ)

def cov (y) := T.χ y-T.a*T.ρ y
def response (z) := (T.a:ℂ)*T.K z + field μ z T.cov

theorem finite (z) : FiniteAt μ z T.cov := (T.paired z).sub ((T.regular z).scale T.a)
theorem integrable : Integrable T.cov μ :=
  T.second.finite.sub (T.first.scale T.bound).finite
theorem total : (∫ y, |T.cov y| ∂μ) ≤ P.B+P.B := T.second.sub (T.first.scale T.bound)

/-- At a point where the ordinary density is positive we use two members of
the Yvon–Born–Green hierarchy. No bound on the external field U appears.
The observations for the third-order term can use different partitions
according to the position of the integration variable. -/
structure Station (R : Reader P) (T : Cloud P μ) (z : ℂ) where
  U : ℂ
  D : ℂ
  E : ℂ
  g : ℂ → ℝ
  f : ℂ → ℝ
  mass : Mass P μ g
  more : Mass P μ f
  pair : ∀ y, |g y| ≤ 1
  good : FiniteAt μ z g
  better : FiniteAt μ z f
  empty : D = U*T.ρ z + 3*field μ z g
  insert : E = (U+3*T.K z)*T.χ z + 3*field μ z f
  fixed : ‖T.K z‖ ≤ P.B
  gradient : ‖D‖ ≤ P.B
  base : R.scan T.a (T.ρ z) (T.χ z)
  samples : ∀ y, Split R T.a (T.ρ z) (T.ρ y) (T.χ y) (g y) (f y)
  smooth : Smooth P (T.cov z) (E-(T.a:ℂ)*D)
  along₁ : ∃ y t, Nonempty (R.scan T.a y t) ∧ smooth.real.f (P.e 30) = t-T.a*y
  along₂ : ∃ y t, Nonempty (R.scan T.a y t) ∧ smooth.imag.f (P.e 30) = t-T.a*y

variable {T} {R : Reader P}

theorem Station.local_bound (H : Station R T z) (h : 1 ≤ P.B*|T.ρ z|^2) :
    Tiny P 10 (T.response z) := by
  have hi := integrated T.first T.second H.mass H.more T.bound (T.single z)
    (T.joint z) T.area H.better H.good (T.paired z) (T.regular z) H.base
    T.single H.pair H.samples
  have he := derivative H.base H.smooth H.along₁ H.along₂
  have hh : Tiny P 61 ((T.χ z:ℂ)-(T.a:ℂ)*T.ρ z) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_mul] using Tiny.ofReal (R.close H.base)
  exact balance H.empty H.insert he hh hi (by simpa using T.single z)
    (by simpa only [norm_pow,Complex.norm_real,Real.norm_eq_abs] using h) H.gradient H.fixed

end Cloud
end Ward
end Laughlin.Plane
