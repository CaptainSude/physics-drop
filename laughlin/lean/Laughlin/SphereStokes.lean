import Laughlin.SecondVariation
import Laughlin.Weitzenbock

/-!
# Two ordinary Stokes identities on the product sphere

Use arbitrary real smooth h on the collision-free open set. All vector
fields being integrated have compact support there, because f does.
In an oriented orthonormal frame the first identity is the vanishing
integral of d(conj f) ∧ d(exp(h) f). The second integrates the
divergence of exp(h) |f|² grad h. Neither assumes an inequality.
-/
noncomputable section
namespace Laughlin.Contact
open MeasureTheory Filter Finset Motion Weighted Tracer Real

variable {X L : Type*} {d : X → X → ℝ} {m : ℕ} {A : Config X m}
  {u : Config X m → ℂ}

namespace Axes
variable (P : Axes d A)
def a (u : Config X m → ℂ) := deriv (fun t ↦ u (P.x.path t)) (0:ℝ)
def b (u : Config X m → ℂ) := deriv (fun t ↦ u (P.y.path t)) (0:ℝ)
def gx (h : Config X m → ℝ) := deriv (fun t ↦ h (P.x.path t)) (0:ℝ)
def gy (h : Config X m → ℝ) := deriv (fun t ↦ h (P.y.path t)) (0:ℝ)
def lap (h : Config X m → ℝ) :=
  deriv (deriv (fun t ↦ h (P.x.path t))) (0:ℝ) + deriv (deriv (fun t ↦ h (P.y.path t))) (0:ℝ)

theorem sum {z : ℂ} (hz : P.Reads u z) : z = P.a u + Complex.I * P.b u := by
  obtain ⟨v,w,hv,hw,rfl⟩ := hz
  rw [a,b,hv.deriv,hw.deriv]

def skew (u : Config X m → ℂ) (h : Config X m → ℝ) :=
  cross (u A) (P.a u) (P.b u) (P.gx h) (P.gy h)
def divergence (u : Config X m → ℂ) (h : Config X m → ℝ) :=
  flux (u A) (P.a u) (P.b u) (P.gx h) (P.gy h) (P.lap h)

end Axes

def field (d : X → X → ℝ) (m : ℕ) (A : Config X m) := log (Weighted.limit d m A)

def ZeroIntegral {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Y → ℝ) :=
  Integrable f ν ∧ ∫ x, f x ∂ν = 0

variable [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NeZero m] {M : Calculus μ d m L}

/-- Smooth is the class of smooth functions on the open set of distinct
points. Values on the diagonals are immaterial. -/
structure Stokes (P : Charts M) where
  frame : ∀ A i, Orthonormal (P.axes A i) i
  smooth : (Config X m → ℝ) → Prop
  chord : ∀ i j, smooth (fun A ↦ d (A i) (A j)^2)
  logarithm : ∀ g, smooth g → (∀ A, Positive (matrix d A) → 0 < g A) → smooth (fun A ↦ log (g A))
  zero : smooth 0
  smul : ∀ (r : ℝ) g, smooth g → smooth (fun A ↦ r * g A)
  sum : ∀ g : Fin m → Config X m → ℝ, (∀ i, smooth (g i)) → smooth (fun A ↦ ∑ i, g i A)
  exterior : ∀ f, Off d M.smooth.test f → ∀ h, smooth h → ∀ i, ZeroIntegral (configMeasure μ m)
    (fun A ↦ exp (h A) * (P.axes A i).skew f h)
  divergence : ∀ f, Off d M.smooth.test f → ∀ h, smooth h → ∀ i, ZeroIntegral (configMeasure μ m)
    (fun A ↦ exp (h A) * (P.axes A i).divergence f h)

namespace Stokes
variable {P : Charts M} (S : Stokes P)

theorem valid : S.smooth (field d m) := by
  have he (A : Config X m) :
      field d m A = (-1/6) * ∑ i, ∑ j, log (d (A i) (A j)^2) := by
    have hx (i j : Fin m) : log (d (A i) (A j)^2) = 2 * log (matrix d A i j) := by
      rw [log_pow,Tracer.matrix]
      push_cast
      split
      · subst j; simp [M.geometry.self]
      · rfl
    unfold field Weighted.limit weight
    simp_rw [log_exp,hx,← Finset.mul_sum]
    ring
  rw [funext he]
  apply S.smul
  apply S.sum (fun i A ↦ ∑ j, log (d (A i) (A j)^2))
  intro i
  apply S.sum (fun j A ↦ log (d (A i) (A j)^2))
  intro j
  by_cases hij : i = j
  · subst j
    simpa [M.geometry.self] using S.zero
  apply S.logarithm _ (S.chord i j)
  intro A ha
  exact pow_pos (by simpa [matrix,hij] using ha i j hij) _

include S in
theorem curvature (ha : Positive (matrix d A)) (i : Fin m) :
    (P.axes A i).lap (field d m) = ((m:ℝ)-1)/3 := by
  have h := S.frame A i
  exact (congrArg₂ (· + ·) (great_derivatives M.geometry ha h.x).second.deriv
    (great_derivatives M.geometry ha h.y).second.deriv).trans (trace ha h)

end Stokes

omit [MeasurableSpace X] [NeZero m] in
theorem exp_field (d : X → X → ℝ) (A : Config X m) :
    exp (field d m A) = Weighted.limit d m A := exp_log (weight_pos _)

end Laughlin.Contact
