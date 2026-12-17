import Laughlin.SectionParseval

/-! # A canonical chart section and measurement for every system size -/
noncomputable section
namespace Laughlin.Coordinates
open Rim Chart Finset MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate
variable {n q m k : ℕ}
open Real
variable {w : ℕ → ℝ}
open Split
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : ℝ}
  {F : Index n → (Fin n → X) → ℂ}
open Sphere
variable {Θ : Type} [MeasurableSpace Θ] {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {C : Affine μ d} {a : X}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem spin_inner (O : Pointed B C) (v : Space n q) :
    ‖v‖^2 = (scalar q n)⁻¹ *
      ∫ x : Fin n → X, Complex.normSq (expand (decode (sphere q) v) (C.coord ∘ x)) /
        metricProd (C.coord ∘ x) q ∂Tracer.configMeasure μ n := by
  obtain ⟨a,(D : AtPole B C a)⟩ := O
  rw [← div_eq_inv_mul,eq_div_iff (scalar_pos q n).ne',mul_comm]
  rw [← norm_sum (sphere_rule B a q n) (allowed_spin q)]
  have he : ∀ᵐ x ∂Tracer.configMeasure μ n, ∀ i, C.point (C.coord (x i)) = x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae C.ae
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [← density D,show C.point ∘ C.coord ∘ x = x from funext hx]

def roundInner (O : Pointed B C) (n m) :
    Chart.Isometry C (sectionOf n m (allowed_spin _)) where
  c := (scalar (flux n m) n)⁻¹
  pos := inv_pos.mpr (scalar_pos _ _)
  norm v := spin_inner O v.val

def measurement (O : Pointed B C) (n : ℕ) : Reading C n where
  E := Space n (flux n 2)
  V := ⊤
  J := complex n (flux n 2)
  S := sectionOf n 2 (allowed_spin _)
  norm := roundInner O n 2
  skew := skew

end Laughlin.Coordinates
