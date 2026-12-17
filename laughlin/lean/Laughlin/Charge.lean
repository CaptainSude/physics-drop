import Laughlin.GuestIntegrals

/-! # The integrated missing number and its two constraints -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}

/-- Missing particle number inside the disc of area u. -/
def deficit (b : ℝ) (f : ℝ → ℝ) (u : ℝ) := b*u - ∫ v in 0..u, f v

def background (k q : ℝ) (N : ℕ) := 1 + q/(k*(N:ℝ))
def excess (b c : ℝ) (f : ℝ → ℝ) (u : ℝ) := deficit b f u - min (b*u) c

structure Laws (k q : ℝ) (N : ℕ) (f : ℝ → ℝ) : Prop where
  coupling : 2 ≤ k
  charge : 0 < q
  size : 0 < N
  regular : Continuous f
  zero : f 0 = 0
  pos : ∀ u ∈ Ioc (0:ℝ) ↑N, 0 < f u
  mass : (∫ u in 0..↑N, f u) = (N:ℝ)
  moment : (∫ u in 0..↑N, u*f u) = ↑N * (degree k q N / power k q N)

section
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Sphere.Angle ν}
  {B : Sphere.Axes μ d R} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem laws (D : Sphere.Regular B) (hk : 2 ≤ k) (hq : 0 < q) (a : X) (n : ℕ) :
    Laws k q (n+1) (profile B k q a n) := by
  have hk' : 0 ≤ k := by linarith only [hk]
  exact ⟨hk,hq,Nat.succ_pos _,continuous B hk' hq.le a n,zero_profile B k hq a n,
    fun _ hu ↦ pos_profile B hk' hq.le a n hu,number B hk' hq.le a n,
    moment_u D hk' hq.le a n⟩
end

theorem primitive_deriv (hf : Continuous f) (u : ℝ) :
    HasDerivAt (fun u ↦ ∫ v in 0..u, f v) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter ..) hf.continuousAt

theorem primitive_cont (hf : Continuous f) : Continuous (fun u ↦ ∫ v in 0..u, f v) :=
  continuous_iff_continuousAt.mpr fun x ↦ (primitive_deriv hf x).continuousAt

theorem deficit_deriv (hf : Continuous f) (b u : ℝ) :
    HasDerivAt (deficit b f) (b-f u) u := by
  simpa [deficit] using ((hasDerivAt_id' u).const_mul b).sub (primitive_deriv hf u)

theorem deficit_cont (hf : Continuous f) (b : ℝ) : Continuous (deficit b f) :=
  continuous_iff_continuousAt.mpr fun x ↦ (deficit_deriv hf b x).continuousAt

theorem excess_cont (hf : Continuous f) (b c : ℝ) : Continuous (excess b c f) :=
  (deficit_cont hf b).sub ((continuous_const.mul continuous_id').min continuous_const)

theorem deficit_difference (hf : Continuous f) (b u v : ℝ) :
    deficit b f v - deficit b f u = ∫ x in u..v, b-f x := by
  rw [deficit,deficit,intervalIntegral.integral_sub (intervalIntegrable_const)
    (hf.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 u)
      (hf.intervalIntegrable u v)]
  ring

namespace Laws
variable (L : Laws k q N f)
include L

theorem large : 0 < k := lt_of_lt_of_le (by norm_num) L.coupling
theorem N_pos : 0 < (N:ℝ) := Nat.cast_pos.mpr L.size
theorem lower : 1 ≤ background k q N :=
  le_add_of_nonneg_right (div_nonneg L.charge.le (mul_pos L.large L.N_pos).le)
theorem bg : 0 < background k q N := zero_lt_one.trans_le L.lower
theorem cut : q/k/background k q N ∈ Ioo (0:ℝ) ↑N := by
  have h : background k q N * (N:ℝ) = (N:ℝ)+q/k := by
    unfold background
    field_simp [L.large.ne',L.N_pos.ne']
  refine ⟨div_pos (div_pos L.charge L.large) L.bg,(div_lt_iff₀ L.bg).mpr ?_⟩
  rw [mul_comm,h]
  exact lt_add_of_pos_left _ L.N_pos

theorem endpoint : deficit (background k q N) f N = q/k := by
  rw [deficit,L.mass,background]
  field_simp [L.large.ne',L.N_pos.ne']
  ring

end Laws
end Laughlin.Guest
