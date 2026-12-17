import Laughlin.BareFilter

/-! # A bound on all extra zero modes, uniform in the ambient flux -/
noncomputable section
namespace Laughlin.Bulk
open Transport MeasureTheory Real Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C c d g r t s v a b : ℝ} {U : Flow S} {O : Orbitals U I X C}
  [MeasurableSpace Y] {ν : Measure Y} {J K A B W : Op E}

open Rim Split Chart
variable {μ : Measure ℂ} {n m q j k N : ℕ} {η : ℝ} {p : X}
  {L : Reach O} (D : FieldEquation O ν) (P : Stack O p μ 0 N)
  (sym : ∀ x y, O.d x y = O.d y x) (hg : 0 < g) (gap : S.band g)
  (hn : 1 ≤ n) (hk : n ≤ N) (hs : 0 < η) (hr : r + η*√n ≤ √n)

variable [IsProbabilityMeasure μ]

def leakage (C g η R : ℝ) :=
  Pole.attenuation (speed C) g (depth C g η/2) R * (edgeFee C g η + 4)

include D sym hg gap hn hk hs hr
theorem reject (h₀ : 0 ≤ r) (ha : Tame O (near O p r) 2 A)
    (hz : S.P 0 (A (P.band N le_rfl).w) = 0) :
    ‖F.starProjection (A (P.band n hk).w)‖^2 ≤ leakage C g η (√n) := by
  have hv : 0 < speed C := (envelope O.large).velocity
  have hd := depth_pos O.large hg hs
  have hp := edgeFee_pos O.large hg hs
  obtain ⟨k,hk'⟩ := Pole.budget hv hg (show 0 < depth C g η/2 by positivity)
    (sqrt_nonneg (n:ℝ)) (show 0 ≤ edgeFee C g η + 4 by positivity)
  have h := squared D P sym hg gap hn hk hs hr h₀ (iterate_tame ha k)
  have hw := (P.band n hk).ground (by unfold flux; omega)
  rw [iterate_column ((P.band N le_rfl).ground le_rfl),iterate_column hw,abs_sub_comm] at h
  have hu : ‖A (P.band N le_rfl).w‖ ≤ 2 := by
    apply (A.le_opNorm _).trans
    rw [(P.band N le_rfl).norm,mul_one]; exact ha.norm
  apply (filtered_lower U hv (A (P.band n hk).w) k).trans
  apply le_trans _ hk'.ground
  apply le_trans (sub_le_iff_le_add.mp (le_trans (le_abs_self _) h))
  apply add_le_add _ ((filtered_upper U hv hg gap hz hu k).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le)
      (pow_nonneg (Pole.theta_pos hv _).le _)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (show (0:ℝ) ≤ 4 by norm_num) (a := edgeFee C g η))
    (exp_pos _).le) (pow_nonneg (by norm_num : 0 ≤ (2:ℝ)) _))
  rw [mul_comm 2 k,pow_mul]; unfold edgeFee; exact le_of_eq (by ring)

theorem zero_modes (h₀ : 0 ≤ r) (ha : Tame O (near O p r) 1 A) (hh : Herm A)
    (ht : F.starProjection (A (P.band N le_rfl).w) ∈ (P.band N le_rfl).space) :
    ‖F.starProjection (A (P.band n hk).w) - P.mean A N • (P.band n hk).w‖ ≤
      √(leakage C g η (√n)) := by
  have h := reject D P sym hg gap hn hk hs hr h₀ (centered_tame ha (P.bound A ha.norm le_rfl))
    (centered_zero P ha.complex hh ht)
  rw [centered_apply,map_sub,map_smul,Submodule.starProjection_eq_self_iff.mpr
    ((P.band n hk).ground (by unfold flux; omega))] at h
  exact le_sqrt_of_sq_le h

end Laughlin.Bulk

