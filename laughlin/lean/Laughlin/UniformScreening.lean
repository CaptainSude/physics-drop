import Laughlin.Observed
import Laughlin.SharpExchange

/-!
# Uniform screening estimates down to a fixed multiple of the magnetic length

The separation δ and cap radius βδ are measured in half chords.
The rate in the exponential is measured in magnetic lengths.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter Finset
open scoped ENNReal Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m N : ℕ} {A : Fin m → X} {K u : ℝ}

structure Bounds (B : Axes μ d R) (m : ℕ) where
  β : ℝ
  U : ℝ
  c : ℝ
  C : ℝ
  pos : 0 < β
  small : 12*β ≤ 1
  onset : 1 ≤ U
  rate : 0 < c
  cost : 0 < C
  observed : ∀ᶠ N : ℕ in atTop, ∀ δ : ℝ, U ≤ √N*δ → δ ≤ 1 →
    ∀ A : Fin m → X, Apart d δ A →
      Observed B N A (β*δ) (C*exp (-c*(√N*δ)))

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero m]

theorem Systems.uniform_screening (S : Systems B m) : Nonempty (Bounds B m) := by
  obtain ⟨K,hk,h⟩ := S.uniform
  obtain ⟨Q,_,_⟩ := Design.exists_for m zero_lt_one 8
  obtain ⟨W⟩ := exists_cutoff hk Q.positive Q.C m
  have hC : 0 < Q.C := by linarith only [Q.large]
  refine ⟨⟨Q.β,W.R,exponent K Q.a m/2,Q.C^23*residual K Q.a m 46,Q.pos,
    Q.small,W.onset,half_pos (exponent_positive hk Q.positive m),
    mul_pos (pow_pos hC _) (residual_pos hk Q.positive _ _),?_⟩⟩
  obtain ⟨j,hj⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (j+2)] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by omega)
  intro δ hu hδ A hA
  let u := √(n+2:ℕ)*δ
  let ℓ := exp (-logRadius (n+2))
  have U : Units (n+2) ℓ := units_at _
  have he : u*ℓ = δ := by unfold u; rw [mul_right_comm,U.scale,one_mul]
  have hr : Q.radius u ℓ = Q.β*δ := by rw [Design.radius,mul_assoc,he]
  have hv := W.onset.trans hu
  have hp : 0 < δ := he ▸ mul_pos (zero_lt_one.trans_le hv) U.pos
  obtain ⟨F⟩ := hj n (by omega) A (fun i j hij ↦ hp.trans_le (hA i j hij))
  have hd : Apart d (12*Q.radius u ℓ) A := by
    rw [hr,← mul_assoc]
    exact fun i j hij ↦ (mul_le_of_le_one_left hp.le Q.small).trans (hA i j hij)
  rw [← hr]
  exact F.observed Q hk W U hu (he.trans_le hδ) hd
    (cost_bound hk Q.positive Q.large hv m 23)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NeZero m] in
theorem Bounds.fixed (F : Bounds B m) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Fin m → X, Apart d δ A →
      Observed B N A (F.β*δ) (F.C*exp (-(F.c*δ)*√N)) := by
  have h : Tendsto (fun N : ℕ ↦ √N*δ) atTop atTop :=
    growing_radius.atTop_mul_const hδ
  filter_upwards [F.observed,h.eventually (eventually_ge_atTop F.U)] with N hN hn
  rw [show -(F.c*δ)*√N = -F.c*(√N*δ) by ring]
  exact hN _ hn hu

end Laughlin.Transport
