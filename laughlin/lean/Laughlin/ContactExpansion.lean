import Laughlin.ExchangeFunction

/-! # Direct quartic remainder for the angle at contact -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}
variable {z : ℂ} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

theorem radial_tail (hb : ∀ k, 0 ≤ b k) (hk : k ≤ n)
    (hs : s ∈ Set.Icc (0:ℝ) 1) :
    radial n b s - radial k b s ∈ Set.Icc (0:ℝ) (s^(2*(k+1))*radial n b 1) := by
  have h₀ := hs.1
  rw [radial,radial,radial,← sum_Ico_eq_sub _ (by omega : k+1 ≤ n+1),mul_sum]
  refine ⟨sum_nonneg fun i _ ↦ mul_nonneg (hb _) (by positivity),?_⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show Ico (k+1) (n+1) ⊆ range (n+1) from fun i hi ↦ mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ ↦ mul_nonneg (by positivity) (mul_nonneg (hb _) (by positivity))))
  apply sum_le_sum
  intro i hi
  have he := (mem_Ico.mp hi).1
  rw [one_pow,mul_one,mul_comm (s^_)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀ hs.2 (by omega)) (hb _)

namespace Bounds
variable (P : Bounds L)
include P

theorem remainder_value (hs : s ∈ Set.Icc (0:ℝ) 1) :
    G s - 1 ∈ Set.Icc (0:ℝ) (s^2*G 1) := by
  have h := P.direct.value P
  refine ⟨sub_nonneg.mpr (P.lower _),?_⟩
  apply le_of_tendsto_of_tendsto ((h s).sub_const 1) ((h 1).const_mul (s^2))
  filter_upwards with n
  have ht := (radial_tail P.nonnegative (Nat.zero_le n) hs).2
  rw [show radial 0 common s = 1 by simp [radial,P.start]] at ht
  exact ht

theorem remainder_moment (hs : s ∈ Set.Icc (0:ℝ) 1) :
    euler G s - 2*common 1*s^2 ∈ Set.Icc (0:ℝ) (s^4*euler G 1) := by
  have h (u) : Tendsto (fun n ↦ radial n (raised common) u) atTop (𝓝 (euler G u)) := by
    simp_rw [← euler_radial]
    exact (P.direct.first P u).const_mul u
  have ht : ∀ᶠ n in atTop, radial n (raised common) s - 2*common 1*s^2 ∈
      Set.Icc (0:ℝ) (s^4*radial n (raised common) 1) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hr := radial_tail (b := raised common)
      (fun k ↦ mul_nonneg (P.nonnegative _) (by positivity)) hn hs
    rw [show radial 1 (raised common) s = 2*common 1*s^2 by
      simp [radial,sum_range_succ,raised]; ring_nf; simp] at hr
    exact hr
  exact ⟨ge_of_tendsto ((h s).sub_const _) (ht.mono fun _ hi ↦ hi.1),
    le_of_tendsto_of_tendsto ((h s).sub_const _) ((h 1).const_mul _) (ht.mono fun _ hi ↦ hi.2)⟩

theorem contact : ∃ A > 0, ∀ s ∈ Set.Icc (0:ℝ) 1,
    |alpha s - (s/2 - 2*common 1*s^2)| ≤ A*s^4 := by
  have hc := P.positive
  have ht := P.pos 1
  refine ⟨2*common 1*G 1 + |euler G 1|,by positivity,?_⟩
  intro s hs
  have he := P.remainder_moment hs
  have h := P.remainder_value hs
  have ha := P.lower s
  have hb := P.pos s
  have hr := mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ 2*common 1*s^2)
  have hp := mul_nonneg (by positivity : 0 ≤ 2*common 1*s^2) h.1
  have hm := mul_le_mul_of_nonneg_left (le_abs_self (euler G 1)) (by positivity : 0 ≤ s^4)
  have hh : alpha s - (s/2 - 2*common 1*s^2) =
      (2*common 1*s^2 * G s - euler G s)/G s := by
    rw [alpha,correction]
    field_simp
    ring
  rw [hh,abs_div,abs_of_pos hb]
  apply (div_le_self (abs_nonneg _) ha).trans
  rw [abs_le]
  constructor
  · linarith only [he.2,hp,hm,show 0 ≤ 2*common 1*G 1*s^4 by positivity]
  linarith only [he.1,hr,show 0 ≤ |euler G 1| *s^4 by positivity]

end Bounds
end Laughlin.Split
