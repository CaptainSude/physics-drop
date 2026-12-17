import Laughlin.SpinTrivialization

/-! # The spherical norm at a split pair and a double zero -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
open Tracer Tracer.Plasma

def pair (z : ℂ) : Config 2 := ![z,-z]
@[simp] theorem pair_zero : pair 0 = 0 := by funext i; fin_cases i <;> simp [pair]

def spinNorm (C : Affine μ d) (n : ℕ) (p : Config 2) :=
  metricProd p n * Z μ d n (C.point ∘ p)

theorem spin_formula (O : AtPole B C a) (p : Config 2) (z : Config n) :
    ‖wave p z*gauge d a (flux n 2) (C.point ∘ z)‖^2 =
      metricProd p n * Tracer.Plasma.kernel d (C.point ∘ p) (C.point ∘ z) := by
  rw [norm_mul,mul_pow,O.magnitude,← div_eq_mul_inv,Complex.sq_norm,C.wave_norm]

theorem weighted [IsProbabilityMeasure μ] (O : AtPole B C a) (p : Config 2)
    (f : (Fin n → X) → ℂ) (h : ∀ z, f (C.point ∘ z) =
      wave p z*gauge d a (flux n 2) (C.point ∘ z)) :
    spinNorm C n p = ∫ x, ‖f x‖^2 ∂configMeasure μ n := by
  rw [spinNorm,Z,← integral_const_mul]
  have he : ∀ᵐ x ∂configMeasure μ n, ∀ i, C.point (C.coord (x i)) = x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae C.ae
  apply integral_congr_ae
  filter_upwards [he] with x hx
  have he' : C.point ∘ C.coord ∘ x = x := funext hx
  have hf := spin_formula O p (C.coord ∘ x)
  rwa [← h,he',eq_comm] at hf

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

namespace AtPole
variable (O : AtPole B C a)
include O

theorem initial (n : ℕ) : spinNorm C n 0 =
    scalar (flux n 2) n * denominator n (sphere (flux n 2)) := by
  refine (weighted O 0 (reference (basis B a (flux n 2))) (fun z ↦ ?_)).trans
    ((sphere_rule B a _ _).reference_mass le_rfl)
  exact O.origin z _ le_rfl

theorem evaluate (n : ℕ) (w : ℂ) : spinNorm C n (pair w) =
    scalar (flux n 2) n * ∑ k ∈ range (n+1), ‖w^2‖^(2*k)*score n k (sphere (flux n 2)) := by
  refine (weighted O (pair w) (assembled (basis B a (flux n 2)) (w^2)) (fun z ↦ ?_)).trans
    ((sphere_rule B a _ _).integral le_rfl _)
  rw [pair,physical]
  exact O.separated z _ le_rfl _

end AtPole
end Laughlin.Split
