import Laughlin.PlaneLengths

/-! # One- and two-point functions on the plane -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

structure Fluid (m : ℕ) where
  ρ : ℕ → (Fin m → ℂ) → ℂ → ℝ
  pair : ℕ → (Fin m → ℂ) → ℂ → ℂ → ℝ
  one : ∀ n A z, |ρ n A z| ≤ 1
  two : ∀ n A z w, |pair n A z w| ≤ 1

namespace Fluid
variable (G : Fluid m)
def point (w : ℂ) : Probe m :=
  fun n o v A ↦ G.ρ n (marks o v A) (place o v w)
def joint (w : ℂ) : Probe m :=
  fun n o v A ↦ G.pair n (marks o v A) o (place o v w)
def conn (n : ℕ) (A : Fin m → ℂ) (z w) :=
  G.pair n A z w - G.ρ n A z * G.ρ n A w

end Fluid

def chart (z : ℂ) (A : Fin m → ℂ) (i) := A i-z

@[simp] theorem from_chart (z : ℂ) (A : Fin m → ℂ) : marks z 1 (chart z A) = A := by
  funext i; simp [chart,marks,place]

@[simp] theorem to_origin (A : Fin m → ℂ) : marks 0 1 A = A := by
  funext i; simp [marks,place]

@[simp] theorem zero_point (z v : ℂ) : place z v 0 = z := by simp [place]
@[simp] theorem from_zero (w : ℂ) : place 0 1 w = w := by simp [place]
@[simp] theorem direct (z w : ℂ) : place z 1 (w-z) = w := by simp [place]

def Inside (b : ℝ) (n : ℕ) (A : Fin m → ℂ) := ∀ i, ‖A i‖ ≤ rim b n

theorem Inside.view (h : Inside b n A) (hz : ‖z‖ ≤ rim b n) : Fits (rim b n) z 1 (chart z A) :=
  ⟨hz,norm_one,fun j ↦ by rw [from_chart]; exact h j⟩

/-- Data are used up to a fixed fraction of the bulk margin. Every step
includes the pole paths and the readout of the recentered probe. At a
macroscopic separation a direct two-region readout can be used. -/
structure Windows (G : Fluid m) (a b c : ℝ) (i : ℕ) : Prop where
  slow : Range a b c i
  fast : Range a b (128*c) i
  start : 16 ≤ i
  room : ∀ k ≥ i, 1 + length a k ≤ (zoom c k).B
  near : ∀ j ≥ i, ∀ w : ℂ, ‖w‖ ≤ length a j/4 →
    Steps a b (128*c) j (G.point w)
  pair : ∀ j ≥ i, ∀ w : ℂ, ‖w‖ ≤ length a j/4 →
    Steps a b (128*c) j (G.joint w)
  split : ∀ k ≥ i, ∀ n, level k ≤ n → n ≤ level (k+1) →
    ∀ A, Inside b n A → ∀ z, ‖z‖ ≤ rim b n → ∀ y, short a k ≤ dist y z →
      Nonempty (Separated (zoom c k) (G.ρ n A z) (G.ρ n A y) (G.pair n A z y))

end Laughlin.Plane

