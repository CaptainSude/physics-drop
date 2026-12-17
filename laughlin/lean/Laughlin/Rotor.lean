import Laughlin.RotationResponse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The two by two unitary action on the spinor sphere -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Complex Filter
open scoped ComplexConjugate Topology
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

def represents (B : Axes μ d R) (a x : X) (z w : ℂ) :=
  ∃ g : ℂ, ‖g‖ = 1 ∧ z = g*h d a x ∧ w = g*B.v a x

def Full (B : Axes μ d R) := ∀ a z w, ‖z‖^2 + ‖w‖^2 = (1:ℝ) →
  ∃ x, represents B a x z w

theorem represents.atPoint (B : Axes μ d R) (a x : X) :
    represents B a x (h d a x) (B.v a x) := ⟨1,norm_one,(one_mul _).symm,(one_mul _).symm⟩

theorem represents.level {a x : X} {z w : ℂ} (H : represents B a x z w) :
    d a x = ‖w‖ := by
  obtain ⟨g,hg,_,rfl⟩ := H
  rw [norm_mul,hg,B.norm,one_mul]

theorem represents.det {a x : X} {z w : ℂ} (H : represents B a x z w) (y : X) :
    d x y = ‖w*h d a y-z*B.v a y‖ := by
  obtain ⟨g,hg,rfl,rfl⟩ := H
  rw [mul_assoc,mul_assoc g (h d a x),← mul_sub,norm_mul,hg,one_mul]
  exact (B.det a x y).symm

theorem Axes.unitSpin (B : Axes μ d R) (a x : X) :
    ‖h d a x‖^2 + ‖B.v a x‖^2 = 1 := by
  rw [h_norm,B.norm,height_sq ((B.area.area _).nn _) (B.area.unit _ _),sub_add_cancel]

structure Rotor (t : ℝ) where
  c₁ : ℝ → ℂ
  c₂ : ℝ → ℂ
  c₃ : ℝ → ℂ
  c₄ : ℝ → ℂ
  id₁ : c₁ t = 1
  id₂ : c₂ t = 0
  id₃ : c₃ t = 0
  id₄ : c₄ t = 1
  d₁ : DifferentiableAt ℝ c₁ t
  d₂ : DifferentiableAt ℝ c₂ t
  d₃ : DifferentiableAt ℝ c₃ t
  d₄ : DifferentiableAt ℝ c₄ t
  unitary : ∀ u z w, ‖c₁ u*z+c₂ u*w‖^2 + ‖c₃ u*z+c₄ u*w‖^2 = ‖z‖^2 + ‖w‖^2

namespace Rotor
variable {t : ℝ} (Q : Rotor t)
def first (u : ℝ) (z w : ℂ) := Q.c₁ u*z+Q.c₂ u*w
def last (u : ℝ) (z w : ℂ) := Q.c₃ u*z+Q.c₄ u*w
def carries (B : Axes μ d R) (a : X) (u : ℝ) (x y : X) :=
  Q.first u (h d a x) (B.v a x) * B.v a y = Q.last u (h d a x) (B.v a x) * h d a y

/-- Transverse spinor velocity. The derivative in the phase direction
drops out of this determinant. -/
def speed (B : Axes μ d R) (a x : X) := ‖deriv
  (fun u ↦ Q.last u (h d a x) (B.v a x) * h d a x -
    Q.first u (h d a x) (B.v a x) * B.v a x) t‖

theorem move {z w z' w' : ℂ} {x y a : X} {u : ℝ}
    (hx : represents B a x z w) (hy : represents B a y z' w')
    (he : Q.first u z w = z') (hf : Q.last u z w = w') : Q.carries B a u x y := by
  obtain ⟨g,hg,rfl,rfl⟩ := hx
  obtain ⟨f,_,rfl,rfl⟩ := hy
  apply mul_left_cancel₀ (norm_pos_iff.mp (by rw [hg]; norm_num) : g ≠ 0)
  unfold first last
  unfold first at he
  unfold last at hf
  linear_combination (B.v a y)*he - (h d a y)*hf

end Rotor
end Laughlin.Sphere
