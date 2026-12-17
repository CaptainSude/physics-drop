import Laughlin.RayDistance

/-!
# The clock for the two outward arcs

Time spent in the first magnetic length is bounded below as the
system grows. The speed at angle θ is at most (1+θ/ℓ)² in magnetic
units. This is the exact loss of two powers used in the response bound.
-/
noncomputable section
namespace Laughlin.Sphere
open Real Set

def clock (ℓ L t : ℝ) := ℓ*L*t / (ℓ+L*(1-t))

variable {ℓ L t : ℝ}

@[simp] theorem clock_zero (ℓ L) : clock ℓ L 0 = 0 := by simp [clock]
theorem clock_one (hl : 0 < ℓ) (L) : clock ℓ L 1 = L := by
  simp only [clock,sub_self,mul_zero,add_zero,mul_one,mul_div_cancel_left₀ _ hl.ne']

variable (hl : 0 < ℓ) (h : 0 ≤ L) (ht : t ∈ Icc (0:ℝ) 1)
include hl h ht

theorem clock_den : 0 < ℓ+L*(1-t) :=
  add_pos_of_pos_of_nonneg hl (mul_nonneg h (sub_nonneg.mpr ht.2))

theorem clock_range : clock ℓ L t ∈ Icc 0 L := by
  have hd := clock_den hl h ht
  have ht₀ := ht.1
  exact ⟨div_nonneg (by positivity) hd.le,(div_le_iff₀ hd).mpr (by
    linarith only [mul_nonneg (show 0 ≤ L*(ℓ+L) by positivity) (sub_nonneg.mpr ht.2)])⟩

theorem clock_rate : ∃ v, HasDerivAt (clock ℓ L) v t ∧
    |v| / ℓ ≤ (1 + clock ℓ L t / ℓ)^2 := by
  have hd := clock_den hl h ht
  let v := ℓ*L*(ℓ+L) / (ℓ+L*(1-t))^2
  refine ⟨v,?_,?_⟩
  · have he := ((hasDerivAt_id' t).const_mul (ℓ*L)).div
      ((((hasDerivAt_id' t).const_sub 1).const_mul L).const_add ℓ) hd.ne'
    apply he.congr_deriv
    dsimp [v]; ring
  have hh : 1 + clock ℓ L t / ℓ = (ℓ+L) / (ℓ+L*(1-t)) := by
    unfold clock; field_simp; ring
  have hv : 0 ≤ v := by unfold v; positivity
  rw [abs_of_nonneg hv,hh,div_pow]
  unfold v
  rw [div_right_comm,mul_assoc,mul_div_cancel_left₀ _ hl.ne']
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_pos hl (show 0 < ℓ+L by positivity)]

end Laughlin.Sphere
