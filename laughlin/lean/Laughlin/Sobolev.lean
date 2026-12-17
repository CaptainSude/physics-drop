import Laughlin.Schur
import Laughlin.Kinetic

/-!
# Ordinary Sobolev inputs and the weighted graph domain

The derivative has one complex component in each oriented spherical
frame. All representatives in the interface are measurable. One may
work in a closed permutation sector throughout.
-/
noncomputable section
namespace Laughlin.Weighted
open MeasureTheory Filter Real Finset Motion
open scoped Topology RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m : ℕ}

def pairing (v w : Fin m → ℂ) := ∑ i, ⟪v i,w i⟫

def full (a : ℂ) (v : Fin m → ℂ) := ‖a‖^2 + norms v

theorem full_nn (a v) : 0 ≤ full (m := m) a v := add_nonneg (sq_nonneg _) (norms_nn _)

structure Sobolev (ν : Measure Y) (m : ℕ) where
  h1 : (Y → ℂ) → Prop
  d : (Y → ℂ) → Y → Fin m → ℂ
  meas : ∀ {f}, h1 f → Measurable f
  dmeas : ∀ {f}, h1 f → ∀ i, Measurable (fun x ↦ d f x i)
  basic : ∀ {f}, h1 f → Integrable (fun x ↦ ‖f x‖^2) ν
  grad : ∀ {f}, h1 f → Integrable (fun x ↦ norms (d f x)) ν

namespace Sobolev
variable (S : Sobolev ν m) {f : Y → ℂ} {w : Y → ℝ}

def density (f : Y → ℂ) (x : Y) := full (f x) (S.d f x)
def mass (w : Y → ℝ) (f : Y → ℂ) := ∫ x, w x * ‖f x‖^2 ∂ν
def energy (w : Y → ℝ) (f : Y → ℂ) := ∫ x, w x * norms (S.d f x) ∂ν
def total (w : Y → ℝ) (f : Y → ℂ) := ∫ x, w x * S.density f x ∂ν

theorem dmeas' (h : S.h1 f) : Measurable (fun x ↦ norms (S.d f x)) :=
  Finset.measurable_sum _ (fun i _ ↦ ((S.dmeas h i).norm.pow_const 2))

theorem measurable (h : S.h1 f) : Measurable (S.density f) :=
  ((S.meas h).norm.pow_const 2).add (S.dmeas' h)

theorem integrable (h : S.h1 f) : Integrable (S.density f) ν :=
  (S.basic h).add (S.grad h)

/-- Exactly the maximal weighted graph domain inside ordinary H¹. -/
structure Domain (w : Y → ℝ) (f : Y → ℂ) : Prop where
  regular : S.h1 f
  state : Integrable (fun x ↦ w x * ‖f x‖^2) ν
  grad : Integrable (fun x ↦ w x * norms (S.d f x)) ν

variable {S}

theorem Domain.int (H : S.Domain w f) : Integrable (fun x ↦ w x * S.density f x) ν := by
  simp_rw [density,full,mul_add]
  exact H.state.add H.grad

theorem Domain.split (H : S.Domain w f) :
    S.total w f = mass (ν := ν) w f + S.energy w f := by
  simp_rw [total,density,full,mul_add]
  exact integral_add H.state H.grad

/-- A consequence of ordinary Rellich and weak compactness in H¹.
The last test is the weak derivative paired with a bounded multiple
of its weak limit. -/
def Rellich (S : Sobolev ν m) := ∀ (u : ℕ → Y → ℂ) (A : ℝ), (∀ k, S.h1 (u k)) →
    (∀ k, (∫ x, S.density (u k) x ∂ν) ≤ A) →
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∃ v, S.h1 v ∧
      Tendsto (fun j ↦ ∫ x, ‖u (l j) x - v x‖^2 ∂ν) atTop (𝓝 0) ∧
      (∀ᵐ x ∂ν, Tendsto (fun j ↦ u (l j) x) atTop (𝓝 (v x))) ∧
      ∀ b : Y → ℝ, Measurable b → (∃ M : ℝ, ∀ x, |b x| ≤ M) →
        Tendsto (fun j ↦ ∫ x, b x * pairing (S.d v x) (S.d (u (l j)) x) ∂ν)
          atTop (𝓝 (∫ x, b x * norms (S.d v x) ∂ν))

def expansion (a : ℂ) (G v : Fin m → ℂ) := a + ∑ i, G i * v i

/-- Compact manifold Green representation with a gradient bound,
in probability volume and oriented orthonormal frames. -/
structure Green (S : Sobolev ν m) (ρ : Y → Y → ℝ) (p : ℕ) where
  C : ℝ
  nn : 0 ≤ C
  kernel : Y → Y → Fin m → ℂ
  bound : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, ∀ i, ‖kernel x y i‖ ≤ C * ray ρ p x y
  value : ∀ {f}, S.h1 f → ∀ᵐ x ∂ν,
    Integrable (fun y ↦ expansion (f y) (kernel x y) (S.d f y)) ν ∧
    f x = ∫ y, expansion (f y) (kernel x y) (S.d f y) ∂ν

end Sobolev
end Laughlin.Weighted
