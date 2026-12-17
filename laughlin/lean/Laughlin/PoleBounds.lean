import Laughlin.SpectralPole

/-! # Ground-frequency extraction and inverse moments -/
noncomputable section
namespace Laughlin.Pole
open Complex Finset

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {b : ι → ℂ}
  {v r g A M : ℝ}

theorem suppression (hv : 0 < v) (hr : 0 ≤ r) (hg : 0 < g)
    (gap : ∀ i ∈ s, g ≤ w i) (mass : ∑ i ∈ s, ‖b i‖ ≤ M) (k : ℕ) :
    |∑ i ∈ s, (b i * p v r (w i)^k).re| ≤ M * θ v g ^ k := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right mass (pow_nonneg (theta_pos hv g).le k))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  apply (abs_re_le_norm _).trans
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (contract hv hr hg (gap i hi)) k) (norm_nonneg _)

theorem isolate [DecidableEq ι] (hv : 0 < v) (hg : 0 < g) (ha : 0 ≤ A)
    {o : ι} (ho : o ∈ s) (hz : w o = 0) (gap : ∀ i ∈ s, i ≠ o → g ≤ w i)
    (mass : ∑ i ∈ s, ‖b i‖ ≤ M)
    (lr : ∀ t, 0 ≤ t → |signal s w b t| ≤ A * Real.exp (v*t)) (k : ℕ) :
    |(b o).re| ≤ 2^k * A + M * θ v g ^ k := by
  have h := at_zero hv (le_refl 0) ha lr k
  rw [← add_sum_erase _ _ ho,hz,retain hv,one_pow,mul_one] at h
  have h' := suppression hv (le_refl 0) hg (s := s.erase o) (w := w)
    (fun i hi ↦ gap i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
    ((sum_le_sum_of_subset_of_nonneg (erase_subset o s) (fun _ _ _ ↦ norm_nonneg _)).trans mass) k
  rcases abs_le.mp h with ⟨h₁,h₂⟩
  rcases abs_le.mp h' with ⟨h₃,h₄⟩
  apply abs_le.mpr; constructor <;> linarith only [h₁,h₂,h₃,h₄]

theorem telescope {ω : ℝ} (hv : 0 < v) (hr : 0 ≤ r) (hg : 0 < g) (hω : g ≤ ω)
    (a : ℂ) (k : ℕ) :
    (a / den r ω * p v r ω^k).re - (a / den r ω * p v r ω^(k+1)).re =
    (a * p v r ω^(k+1)).re / (2*v) := by
  have hn : den r ω ≠ 0 := norm_pos_iff.mp (hg.trans_le (den_floor hω r))
  have hl : ((2*v:ℝ):ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hp := den_ne (show 0 < 2*v+r by positivity) ω
  rw [← sub_re,← div_ofReal_re]
  congr 1
  rw [pow_succ,p]
  rw [show den (2*v+r) ω = ((2*v:ℝ):ℂ) + den r ω by
    simp only [den,ofReal_add]; ring] at hp ⊢
  field_simp
  ring

def moment (s : Finset ι) (w : ι → ℝ) (b : ι → ℂ) (v r : ℝ) (k : ℕ) :=
  ∑ i ∈ s, (b i / den r (w i) * p v r (w i)^k).re

theorem truncate (hv : 0 < v) (hr : 0 ≤ r) (hg : 0 < g) (ha : 0 ≤ A)
    (gap : ∀ i ∈ s, g ≤ w i) (lr : ∀ t, 0 ≤ t → |signal s w b t| ≤ A * Real.exp (v*t))
    (k : ℕ) :
    |moment s w b v r 0 - moment s w b v r k| ≤ (2^k-1)*A/v := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply (abs_sub_le _ (moment s w b v r k) _).trans
    have h : |moment s w b v r k - moment s w b v r (k+1)| ≤ 2^(k+1)*A/(2*v) := by
      rw [moment,moment,← sum_sub_distrib,sum_congr rfl
        (fun i hi ↦ telescope hv hr hg (gap i hi) (b i) k),← Finset.sum_div,
        abs_div,abs_of_pos (by positivity : 0 < 2*v)]
      exact div_le_div_of_nonneg_right (at_zero hv hr ha lr (k+1)) (by positivity)
    apply (add_le_add ih h).trans_eq
    rw [pow_succ]
    ring

theorem inverse (hv : 0 < v) (hr : 0 ≤ r) (hg : 0 < g) (ha : 0 ≤ A)
    (gap : ∀ i ∈ s, g ≤ w i) (mass : ∑ i ∈ s, ‖b i‖ ≤ M)
    (lr : ∀ t, 0 ≤ t → |signal s w b t| ≤ A * Real.exp (v*t)) (k : ℕ) :
    |∑ i ∈ s, (b i / den r (w i)).re| ≤ 2^k*A/v + M/g * θ v g^k := by
  have hmass : ∑ i ∈ s, ‖b i / den r (w i)‖ ≤ M/g := by
    apply le_trans _ (div_le_div_of_nonneg_right mass hg.le)
    rw [Finset.sum_div]
    apply sum_le_sum
    intro i hi
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hg (den_floor (gap i hi) r)
  have h : |moment s w b v r k| ≤ M/g * θ v g^k := suppression hv hr hg gap hmass k
  have hm : |moment s w b v r 0| ≤ 2^k*A/v + M/g * θ v g^k := by
    apply (show |moment s w b v r 0| ≤ |moment s w b v r 0 - moment s w b v r k| + |moment s w b v r k| by
      simpa using abs_add_le (moment s w b v r 0 - moment s w b v r k) (moment s w b v r k)).trans
    exact add_le_add ((truncate hv hr hg ha gap lr k).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (sub_le_self _ zero_le_one) ha) hv.le)) h
  simpa [moment] using hm

end Laughlin.Pole
