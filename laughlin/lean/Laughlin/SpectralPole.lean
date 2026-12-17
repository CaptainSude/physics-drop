import Laughlin.Barrier
import Laughlin.Braid

/-!
# A rational filter for finite spectra

At velocity v use the resolvent multiplier
p(ω) = 2v / (2v+r−iω). Its modulus on the excited spectrum is at
most θ < 1 even when r = 0. The propagation cost of multiplying once
by p is at most 2, uniformly in the shift r ≥ 0.
-/
noncomputable section
namespace Laughlin.Pole
open Complex Finset Braid

def den (r ω : ℝ) : ℂ := r - ω*I
def p (v r ω : ℝ) : ℂ := ((2*v:ℝ):ℂ) / den (2*v+r) ω
def θ (v g : ℝ) := 2*v / Real.sqrt ((2*v)^2 + g^2)

theorem norm_den (r ω : ℝ) : ‖den r ω‖ = Real.sqrt (r^2 + ω^2) := by
  simp [den,Complex.norm_def,normSq_apply,pow_two]

variable {v r g ω A : ℝ}

theorem den_ne (hr : 0 < r) (ω : ℝ) : den r ω ≠ 0 := by
  rw [← norm_pos_iff,norm_den]
  positivity

theorem den_floor (hω : g ≤ ω) (r : ℝ) : g ≤ ‖den r ω‖ := by
  rw [norm_den]
  exact hω.trans (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

theorem theta_small (hv : 0 < v) (hg : 0 < g) : θ v g < 1 := by
  rw [θ,div_lt_one (by positivity),Real.lt_sqrt (by positivity)]
  exact lt_add_of_pos_right _ (by positivity)

theorem theta_pos (hv : 0 < v) (g) : 0 < θ v g := by unfold θ; positivity

theorem contract (hv : 0 < v) (hr : 0 ≤ r) (hg : 0 < g) (hω : g ≤ ω) :
    ‖p v r ω‖ ≤ θ v g := by
  rw [p,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*v),norm_den,θ]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply Real.sqrt_le_sqrt
  exact add_le_add (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hr) 2)
    (pow_le_pow_left₀ hg.le hω 2)

theorem retain (hv : 0 < v) : p v 0 0 = 1 := by
  simp [p,den,hv.ne']

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {b : ι → ℂ}

def signal (s : Finset ι) (w : ι → ℝ) (b : ι → ℂ) (t : ℝ) :=
  ∑ i ∈ s, (b i * phase (w i*t)).re

def weighted (v r : ℝ) (w : ι → ℝ) (b : ι → ℂ) (k : ℕ) (i : ι) :=
  b i * p v r (w i)^k

theorem magnitude (s : Finset ι) (w : ι → ℝ) (b : ι → ℂ) (t : ℝ) :
    |signal s w b t| ≤ ∑ i ∈ s, ‖b i‖ := by
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i _
  exact (abs_re_le_norm _).trans_eq (by rw [norm_mul,phase_norm,mul_one])

theorem rotate (ω t : ℝ) : HasDerivAt (fun u ↦ phase (ω*u)) (ω*I*phase (ω*t)) t := by
  have h := circle_deriv 1 ω t
  unfold velocity circle at h
  simpa using h

theorem step (hv : 0 < v) (hr : 0 ≤ r) (a : ℂ) (ω t : ℝ) :
    HasDerivAt (fun u ↦ (a*p v r ω * phase (ω*u)).re)
      ((2*v+r)*(a*p v r ω * phase (ω*t)).re - 2*v*(a * phase (ω*t)).re) t := by
  have h := reCLM.hasFDerivAt.comp_hasDerivAt t ((rotate ω t).const_mul (a*p v r ω))
  apply h.congr_deriv
  have he : a*p v r ω * (ω*I*phase (ω*t)) =
      ((2*v+r:ℝ):ℂ) * (a*p v r ω * phase (ω*t)) - ((2*v:ℝ):ℂ) * (a * phase (ω*t)) := by
    have hp : p v r ω * den (2*v+r) ω = ((2*v:ℝ):ℂ) :=
      div_mul_cancel₀ _ (den_ne (by positivity) _)
    unfold den at hp
    linear_combination -a*phase (ω*t)*hp
  change (a*p v r ω * _).re = _
  rw [he,sub_re]
  simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

theorem iterate (hv : 0 < v) (hr : 0 ≤ r) (ha : 0 ≤ A)
    (h : ∀ t, 0 ≤ t → |signal s w b t| ≤ A * Real.exp (v*t))
    (k : ℕ) (t) (ht : 0 ≤ t) :
    |signal s w (weighted v r w b k) t| ≤ 2^k * A * Real.exp (v*t) := by
  induction k generalizing t with
  | zero => simpa [signal,weighted] using h t ht
  | succ k ih =>
    rw [pow_succ',mul_assoc 2 (2^k)]
    apply barrier hv hr (by positivity) ih _ (magnitude s w _) t ht
    intro u
    have hd := HasDerivAt.fun_sum (u := s)
      fun i _ ↦ step hv hr (weighted v r w b k i) (w i) u
    unfold signal
    simpa only [signal,weighted,pow_succ,← mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum] using hd

theorem at_zero (hv : 0 < v) (hr : 0 ≤ r) (ha : 0 ≤ A)
    (h : ∀ t, 0 ≤ t → |signal s w b t| ≤ A * Real.exp (v*t)) (k : ℕ) :
    |∑ i ∈ s, (b i * p v r (w i)^k).re| ≤ 2^k * A := by
  simpa [signal,weighted] using iterate hv hr ha h k 0 le_rfl

end Laughlin.Pole
