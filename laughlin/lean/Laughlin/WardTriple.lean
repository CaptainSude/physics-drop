import Laughlin.PlaneSlope

/-! # Cancellation of the third-order density term

The equations will be cross-multiplied. Here a is the density at the
fixed list, x and y denote the two one-point densities, b and c append
one point to the list, d is the pair, and t appends both.
-/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

namespace Ward

/-- The field argument depends on exactly two kinds of measurements.
The planar and spherical constructions supply them by different means. -/
structure Reader (P : Precision) where
  scan : ℝ → ℝ → ℝ → Type 1
  close : ∀ {a b c}, scan a b c → |c-a*b| ≤ P.e 61
  ball : (ℂ → ℝ) → ℂ → ℝ → ℝ → Type 1
  point : ∀ {ρ z h s}, ball ρ z h s → 0 < h → 0 < s →
    ∃ w ∈ Metric.closedBall z h, s ≤ ρ w

variable {R : Reader P}

def residual (a x y b c d t : ℝ) := x*t - b*d - x^2*(c-a*y)

def Split (R : Reader P) (a x y c d t : ℝ) :=
  (Nonempty (R.scan x c t) ∧ Nonempty (R.scan x y d)) ∨
  (Nonempty (R.scan a d t) ∧ Nonempty (R.scan a y c))

theorem triple (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : |b| ≤ 1) (hd : |d| ≤ 1)
    (h : R.scan a x b) (ht : Split R a x y C d t) :
    |residual a x y b C d t| ≤ P.e 59 := by
  have aux {x y : ℝ} (hi : |x| ≤ 1) (hj : |y| ≤ P.e 61) :
      |x*y| ≤ P.e 61 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hi).trans hj
  have hh {x y z : ℝ} (hi : |x| ≤ P.e 61) (hj : |y| ≤ P.e 61) (hk : |z| ≤ P.e 61) :
      |x-y-z| ≤ P.e 59 := by
    have hw := (abs_sub ..).trans ((add_le_add hi hj).trans (P.two 60))
    exact (abs_sub ..).trans ((add_le_add hw (hk.trans (P.weaker (by decide : 60 ≤ 61)))).trans
      (P.two 59))
  rcases ht with ⟨⟨hl⟩,⟨hr⟩⟩|⟨⟨hl⟩,⟨hr⟩⟩
  · have hu := hh (aux hx (R.close hl)) (aux hb (R.close hr))
      (aux (by rw [abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hy : |x*y| ≤ 1) (R.close h))
    exact (congrArg abs (show residual a x y b C d t =
      x*(t-x*C)-b*(d-x*y)-x*y*(b-a*x) by unfold residual; ring)).trans_le hu
  have hu := hh (aux hx (R.close hl)) (aux hd (R.close h))
    (aux (by rw [sq,abs_mul]; exact mul_le_one₀ hx (abs_nonneg _) hx : |x^2| ≤ 1) (R.close hr))
  exact (congrArg abs (show residual a x y b C d t =
    x*(t-a*d)-d*(b-a*x)-x^2*(C-a*y) by unfold residual; ring)).trans_le hu

theorem derivative (h : R.scan a x b) (T : Smooth P (b-a*x) v)
    (h₁ : ∃ y t, Nonempty (R.scan a y t) ∧ T.real.f (P.e 30) = t-a*y)
    (h₂ : ∃ y t, Nonempty (R.scan a y t) ∧ T.imag.f (P.e 30) = t-a*y) :
    Tiny P 28 v := by
  have aux {z : ℝ} (h' : ∃ y t, Nonempty (R.scan a y t) ∧ z = t-a*y) :
      |z-(b-a*x)| ≤ P.e 60 := by
    obtain ⟨y,t,⟨ht⟩,rfl⟩ := h'
    exact (abs_sub ..).trans ((add_le_add (R.close ht) (R.close h)).trans (P.two 60))
  exact T.small (aux h₁) (aux h₂)

end Ward
end Laughlin.Plane
