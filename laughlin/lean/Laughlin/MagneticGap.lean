import Laughlin.SectorDynamics
import Laughlin.PinTraceZero

/-! # A bound for the reduced inverse on a magnetic-length track -/
noncomputable section
namespace Laughlin.Microscopic
open Real Chart Transport Filter MeasureTheory Sphere Dynamics Spin Braid Set
open scoped Topology RealInnerProductSpace
variable {n : ℕ} {s K R T t ε ℓ : ℝ} {p v : ℝ → Config 2}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {r : Angle ν}
  {B : Axes μ d r} {C : Affine μ d} {z : Config 2}
open Split
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : Dynamics.Motion E} {S : Section A.V A.J n 2}

theorem reduced_inverse {D : ℝ} {F : Submodule ℝ E}
    (h : vanishes S z t) (hz : Function.Injective z) (h₀ : A.w 0 ∈ A.V)
    (number : ∀ u ∈ A.V, F.starProjection u ∈ A.V)
    (ker : ∀ u ∈ F, ⟪u,A.H t u⟫ = 0) (hn : 0 ≤ D)
    (gap : ∀ u, defect F u ^ 2 ≤ D * ⟪u,A.H t u⟫) :
    InverseBound A.V (A.H t) (A.w t) (A.J (A.w t)) D := by
  intro x hx
  let y := x - proj A t x
  have hH : A.H t y = A.H t x := by
    unfold y proj
    rw [map_sub,map_add,map_smul,map_smul,A.comm,A.ground,map_zero,smul_zero,smul_zero,
      add_zero,sub_zero]
  have hg := gap y
  have he : F.starProjection y = 0 := off_line h hz h₀ number ker hx
  rw [defect,he,sub_zero,hH] at hg
  have hb : ‖y‖ ≤ D*‖A.H t x‖ := by
    by_cases hy : y = 0
    · rw [hy,norm_zero]; positivity
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hy)
    rw [← sq]
    exact hg.trans ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hn).trans_eq
      (by ring))
  rw [add_assoc]
  apply (norm_le_norm_sub_add x (proj A t x)).trans
  refine add_le_add hb ((norm_add_le _ _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,A.iso,A.unit,mul_one,mul_one]

/-- Coordinates of the Hamiltonian at an instant. The point model records
the reduced one-body trace, including its normalization. The inputs do
not include a coercivity bound with either one or two moving pins. -/
structure Lab (C : Affine μ d) (S : Section A.V A.J n 2)
    (z : Config 2) (K R t : ℝ) where
  U : Type
  Y : Type
  Z : Type
  [nU : NormedAddCommGroup U]
  [iU : InnerProductSpace ℝ U]
  [fU : FiniteDimensional ℝ U]
  [nY : NormedAddCommGroup Y]
  [sY : NormedSpace ℝ Y]
  [nZ : NormedAddCommGroup Z]
  [sZ : NormedSpace ℝ Z]
  ℓ : ℝ
  D : (Fin 2 → X) → U →ₗ[ℝ] Y
  compressed : Jets.Bundle μ d n K R ℓ D
  lift : Jets.Lift μ 2 (D (C.point ∘ z)) E Z
  point : Jets.Ordinary d n (C.point ∘ z) lift
  form : ∀ x, ⟪x,A.H t x⟫ = point.energy x
  number : ∀ x ∈ A.V, lift.zeroSpace.starProjection x ∈ A.V
  lll : vanishes S z t

attribute [local instance] Lab.nU Lab.iU Lab.fU Lab.nY Lab.sY Lab.nZ Lab.sZ

def inverse (K R s : ℝ) := Jets.softCost 2 K R / room s ^ Jets.loss 2

theorem inverse_nn (K R s : ℝ) : 0 ≤ inverse K R s :=
  div_nonneg (Jets.soft_nn ..) (pow_nonneg (le_min zero_le_one (by positivity)) _)

theorem Lab.estimate (D : Lab C S (p t) K R t) (hn : 2 ≤ n) (hs : 0 < s)
    (hr : radius n s ≤ 1/3) (track : Track (radius n s) 1 p v)
    (h₀ : A.w 0 ∈ A.V) :
    InverseBound A.V (A.H t) (A.w t) (A.J (A.w t)) (inverse K R s) := by
  have hq : 2*2 ≤ flux n 2 := by unfold flux; omega
  have h := (track.apart_sphere C D.compressed.geometry t).weaken
    (clearance_bound (by omega) hs.le hr D.compressed.positive D.compressed.magnetic)
  refine reduced_inverse D.lll (track.distinct t) h₀ D.number
    (fun _ hu ↦ (D.form _).trans (D.point.vanish hu)) (inverse_nn ..) (fun u ↦ ?_)
  rw [D.form,inverse,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (room_pos hs) _),mul_comm]
  exact Jets.soft_gap D.compressed hn hq D.point (room_pos hs) (min_le_left _ _) h u

end Laughlin.Microscopic
