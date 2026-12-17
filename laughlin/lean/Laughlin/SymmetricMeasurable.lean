import Laughlin.SymmetricColumn

/-! # Measurability of the explicit coherent fields, including at the chart pole -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}

variable (B : Axes μ d R) (o : X)

theorem ray_meas (b : Bool) : Measurable (fun x ↦ ray B o x b) := by
  cases b
  · exact B.h_meas _
  exact B.meas _

theorem mate_meas (b : Bool) : Measurable (fun x ↦ mate (ray B o x) b) := by
  have hc : Measurable (fun z : ℂ ↦ conj z) := by fun_prop
  cases b
  · exact (hc.comp (ray_meas B o true)).neg
  exact hc.comp (ray_meas B o false)

theorem mode_meas (q : ℕ) (b : Bool) :
    Measurable (fun x ↦ mode q (ray B o x) b) := by
  apply measurable_pi_lambda
  intro σ
  cases b
  · change Measurable (fun x ↦ ground q (ray B o x) σ)
    simp_rw [pure,mono]
    exact ((ray_meas B o true).pow_const _).mul ((ray_meas B o false).pow_const _)
  change Measurable (fun x ↦ excited q (ray B o x) σ)
  simp_rw [excited_value,tangent]
  have h := ray_meas B o true
  have h' := ray_meas B o false
  have g := mate_meas B o true
  have g' := mate_meas B o false
  exact measurable_const.mul ((((measurable_const.mul (h.pow_const _)).mul g).mul
    (h'.pow_const _)).add ((h.pow_const _).mul ((measurable_const.mul (h'.pow_const _)).mul g')))

def atom (q : ℕ) (l : Label X) := l.phase • mode q (ray B o l.point) l.first

def operator (q : ℕ) (l : Label X) := column q l.create (atom B o q l)

theorem regular (q : ℕ) (b j : Bool) :
    StronglyMeasurable (fun x ↦ operator B o q (atPoint b j x)) := by
  simp only [operator,atom,atPoint,one_smul]
  exact (column q b).continuous.comp_stronglyMeasurable (mode_meas B o q j).stronglyMeasurable

end Laughlin.Occupied
