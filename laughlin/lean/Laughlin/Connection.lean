import Laughlin.Microscope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# From real forces to the Berry connection

The inner product is linear in its second argument. For the holomorphic
section S the connection of S / ‖S‖ on a tangent v is
  −Im ⟨S, dS(v)⟩ / ‖S‖² = (1/2) d log ‖S‖² (i v).
We work in the affine spinor chart used in the polynomial proof.
-/

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace Laughlin.Chart
variable {m : ℕ}

def eta (z v : ℂ) := (conj z * v).im / (1 + normSq z)

def metricLog (z v : ℂ) := 2 * (conj z * v).re / (1 + normSq z)

def pairLog (z w v : ℂ) := 2 * (v / (z-w)).re - metricLog z v

def area (z v : Config m) := ∑ i, eta (z i) (v i)

/-- Each unordered pair contributes Im((vᵢ−vⱼ)/(zᵢ−zⱼ)). -/
def winding (z v : Config m) := ∑ i, ∑ j, (v i / (z i - z j)).im

theorem eta_rotate (z v : ℂ) : metricLog z (I * v) = -2 * eta z v := by
  unfold metricLog eta
  rw [mul_left_comm, I_mul_re]
  ring

theorem pair_rotate (z w v : ℂ) :
    pairLog z w (I * v) = -2 * (v/(z-w)).im + 2 * eta z v := by
  unfold pairLog
  rw [mul_div_assoc, I_mul_re, eta_rotate]
  ring

theorem winding_symmetric (z v : Config m) :
    2 * winding z v = ∑ i, ∑ j, ((v i - v j) / (z i - z j)).im := by
  have h : ∀ i j, ((v i - v j) / (z i - z j)).im =
      (v i / (z i - z j)).im + (v j / (z j - z i)).im := by
    intro i j
    rw [sub_div, sub_im, ← neg_sub (z i) (z j), div_neg, neg_im, sub_eq_add_neg]
  unfold winding
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ (v j / (z j - z i)).im), two_mul]

theorem winding_two (z v : Config 2) :
    winding z v = ((v 0 - v 1) / (z 0 - z 1)).im := by
  simp only [winding, Fin.sum_univ_two, sub_self, div_zero, zero_im, zero_add, add_zero]
  rw [sub_div, sub_im, ← neg_sub (z 0) (z 1), div_neg, neg_im, sub_eq_add_neg (_ : ℝ)]

/-- Pair coefficients in the direction obtained by rotating the i-th tangent
through +π/2. A self-interaction is absent. -/
def bare (z v : Config m) (i j : Fin m) :=
  if i = j then 0 else pairLog (z i) (z j) (I * v i)

theorem bare_sum (z v : Config m) :
    (∑ i, ∑ j, bare z v i j) =
    -2 * winding z v + 2 * ((m:ℝ)-1) * area z v := by
  have h : ∀ i j, bare z v i j =
      -2 * (v i / (z i - z j)).im +
        (2 * eta (z i) (v i) - (if i = j then 2 * eta (z i) (v i) else 0)) := by
    intro i j
    by_cases hij : i = j
    · simp [bare, hij]
    · simp [bare, hij, pair_rotate]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp [winding, area, ← Finset.mul_sum]
  ring

/-- Holomorphic conversion, expressed in terms of a single matrix element.
The two factors of 2 and the orientation enter here. -/
theorem holomorphic_sign (inner : ℂ) (sqNorm : ℝ) :
    -inner.im / sqNorm = (2 * (I * inner).re / sqNorm) / 2 := by
  rw [I_mul_re]
  ring

def modelConnection (N : ℝ) (z v : Config m) :=
  -(N + ((m:ℝ)-1)/3) * area z v + winding z v / 3

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {V : Measure X} {ν : Measure Θ} {s : Scale} {T : Tests}
  {G : Surface V Θ s m} {P : Gas G T}

/-- Unscreened chart identities. Each probe at a hole points in the
rotated velocity direction; speed converts its unit component to that
direction. The last equality is the logarithmic derivative of the squared
norm of the holomorphic section, before screening is used. -/
structure Tangent (P : Gas G T) (ν : Measure Θ) (z v : Config m) where
  p : Fin m → Probe G ν
  speed : Fin m → ℝ
  speed_bound : ∀ i, |speed i| ≤ s.B
  geometry : ∀ i j, speed i * (p i).c j = bare z v i j
  inner : ℂ
  sqNorm : ℝ
  positive : 0 < sqNorm
  normDerivative :
    2 * (I * inner).re / sqNorm =
    (∑ i, speed i * (p i).field P) + G.N * ∑ i, metricLog (z i) (I * v i)

namespace Tangent
variable {z v : Config m} (p : Tangent P ν z v)

/-- The actual Berry connection of this section in direction v. -/
def berry := -p.inner.im / p.sqNorm

theorem logForce (scr : Screening P ν) :
    s.Err 25 ((∑ i, p.speed i * (p.p i).field P) +
      (-2 * winding z v + 2 * ((m:ℝ)-1) * area z v) / 3) := by
  have h := Scale.Err.sum (fun i ↦ (scr.force (p.p i)).smul (p.speed_bound i))
    (by simpa using G.count)
  simp_rw [mul_add, ← mul_div_assoc, Finset.mul_sum, p.geometry,
    Finset.sum_add_distrib, ← Finset.sum_div, bare_sum] at h
  exact h

theorem connection (scr : Screening P ν) :
    s.Err 25 (p.berry - modelConnection G.N z v) := by
  have h := abs_le.mp (p.logForce scr).bound
  unfold berry modelConnection
  rw [holomorphic_sign, p.normDerivative]
  simp_rw [eta_rotate, ← Finset.mul_sum]
  unfold area at *
  apply abs_le.mpr
  constructor <;> linarith only [h, s.nn 25]

end Tangent
end Laughlin.Chart
