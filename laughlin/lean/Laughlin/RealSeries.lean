import Laughlin.PlanarCharge

/-! # The real Gaussian series for the limiting density -/
noncomputable section
namespace Laughlin.Rim
open Guest Filter Set Real MeasureTheory
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {q c C M u v : ℝ}

variable {m : ℕ} {p : Bool} {g : ℝ}

def gaussian (r : ℕ → ℝ) (z : ℝ) :=
  Real.exp (-z) * ∑' j, ((flat j)⁻¹ * z^j * r j)

theorem gaussian_eq (r : ℕ → ℝ) (z : ℝ) : (gaussian r z : ℂ) = poisson r z := by
  rw [gaussian,poisson,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,
    Complex.ofReal_tsum,entire]
  refine congrArg _ (tsum_congr fun j ↦ ?_)
  rw [term,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow]

theorem explicit (m p u) : curve m p u = constant p * gaussian (limit m p) (3*u) := by
  have he : extension m p u = ((constant p * gaussian (limit m p) (3*u) : ℝ) : ℂ) := by
    rw [extension,Complex.ofReal_mul,gaussian_eq,Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [curve,he,Complex.ofReal_re]

theorem pos_constant (p) : 0 < constant p := by cases p <;> norm_num [constant]

theorem gaussian_pos {r : ℕ → ℝ} (hr : ∀ j, r j ∈ Icc (0:ℝ) 1)
    (hu : 0 < u) (he : ∃ j, 0 < r j) : 0 < gaussian r u := by
  have hh : Summable (fun j ↦ (flat j)⁻¹ * u^j * r j) := by
    refine (Real.summable_pow_div_factorial u).of_nonneg_of_le (fun j ↦
      mul_nonneg (by unfold flat; positivity) (hr j).1) ?_
    intro j
    rw [div_eq_inv_mul]
    exact mul_le_of_le_one_right (by unfold flat; positivity) (hr j).2
  obtain ⟨j,hj⟩ := he
  have hv : 0 < flat j := Nat.cast_pos.mpr j.factorial_pos
  apply mul_pos (exp_pos _)
  exact (show 0 < (flat j)⁻¹*u^j*r j by positivity).trans_le
    (hh.le_tsum j (fun i _ ↦ mul_nonneg (by unfold flat; positivity) (hr i).1))

theorem Uniform.curve_pos (H : Uniform m C g) (L : MagneticLimit q F (curve m p))
    (hu : 0 < u) : 0 < curve m p u := by
  have he : ∃ j, 0 < limit m p j := by
    by_contra! hn
    have hz j : limit m p j = 0 := le_antisymm (hn j) (H.interval p j).1
    obtain ⟨x,hx⟩ := (L.sum_rule.1.eventually (lt_mem_nhds zero_lt_one)).exists
    simp [explicit,gaussian,hz] at hx
  rw [explicit]
  exact mul_pos (pos_constant p) (gaussian_pos (H.interval p) (by positivity) he)

end Laughlin.Rim
