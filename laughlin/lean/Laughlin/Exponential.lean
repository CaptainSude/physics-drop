import Laughlin.SineMoments

/-!
# Exponential clustering and exponential response from real-time bounds

The integer order of the filter is chosen as a function of distance.
The only constants in the output are the spectral gap, the velocity,
the decay rate and the input norms.
-/
noncomputable section
namespace Laughlin.Pole
open Real Finset

def slope (θ κ : ℝ) := κ / (2*(log 2 - log θ))
def rate (v g κ : ℝ) := -(slope (θ v g) κ * log (θ v g))
def cost (v g : ℝ) := (2 + 1/v + 1/g) / θ v g
def attenuation (v g κ d : ℝ) := cost v g * exp (-(rate v g κ)*d)

variable {a v g κ d M : ℝ}

theorem rate_pos (hv : 0 < v) (hg : 0 < g) (hk : 0 < κ) : 0 < rate v g κ := by
  have h₁ := log_neg (theta_pos hv g) (theta_small hv hg)
  have h₂ : 0 < log 2 - log (θ v g) := sub_pos.mpr (h₁.trans (log_pos (by norm_num)))
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos hk (by positivity)) h₁)

theorem order (ha : 0 < a) (hu : a < 1) (hk : 0 < κ) (hd : 0 ≤ d) :
    ∃ n : ℕ, 2^(2*n)*exp (-κ*d) ≤ a^(2*n) ∧
      a^n ≤ exp ((slope a κ * log a)*d)/a := by
  have h₁ := log_neg ha hu
  have h₂ : 0 < log 2 - log a := sub_pos.mpr (h₁.trans (log_pos (by norm_num)))
  have h₃ : 0 < slope a κ := div_pos hk (by positivity)
  let n := ⌊slope a κ*d⌋₊
  have hl : (n:ℝ) ≤ slope a κ*d := Nat.floor_le (mul_nonneg h₃.le hd)
  have hr : slope a κ*d ≤ (n:ℝ)+1 := (Nat.lt_floor_add_one _).le
  refine ⟨n,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right hl h₂.le
    have he : slope a κ*d*(log 2-log a) = κ*d/2 := by
      unfold slope; field_simp
    rw [he] at h
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,log_pow]
    push_cast
    linarith only [h]
  rw [le_div_iff₀ ha,← log_le_log_iff (by positivity) (exp_pos _),
    log_mul (by positivity) ha.ne',log_pow,log_exp]
  linarith only [mul_le_mul_of_nonpos_right hr h₁.le]

theorem cost_pos (hv : 0 < v) (hg : 0 < g) : 0 < cost v g :=
  div_pos (by positivity) (theta_pos hv g)

structure Budget (v g κ d M : ℝ) (n : ℕ) : Prop where
  ground : 2^(2*n)*(M*exp (-κ*d)) + M*θ v g^(2*n) ≤ attenuation v g κ d * M
  response : 2^(2*n)*(M*exp (-κ*d))/v + M/g * θ v g^(2*n) ≤ attenuation v g κ d * M
  density : (2^(2*n)*(M*exp (-κ*d))/v + M/g * θ v g^(2*n)) * (θ v g^n)⁻¹ +
    M / (θ v g^n)⁻¹ ≤ attenuation v g κ d * M

theorem budget (hv : 0 < v) (hg : 0 < g) (hk : 0 < κ) (hd : 0 ≤ d) (hm : 0 ≤ M) :
    ∃ n : ℕ, Budget v g κ d M n := by
  have hp := theta_pos hv g
  have hu := theta_small hv hg
  obtain ⟨n,h₁,h₂⟩ := order hp hu hk hd
  let x := θ v g^n
  let Y := 2 + 1/v + 1/g
  have hx : 0 < x := pow_pos hp _
  have hx' : x ≤ 1 := pow_le_one₀ hp.le hu.le
  have hy : 0 < Y := by unfold Y; positivity
  have h₃ : 2^(2*n)*(M*exp (-κ*d)) ≤ M*x^2 := by
    rw [mul_left_comm,show x^2 = θ v g^(2*n) by rw [mul_comm 2 n,pow_mul]]
    exact mul_le_mul_of_nonneg_left h₁ hm
  have h₄ : Y*M*x ≤ attenuation v g κ d * M := by
    apply (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hy.le hm)).trans_eq
    unfold attenuation cost rate Y
    rw [neg_neg]; ring
  have h₅ : M*x^2 ≤ M*x := mul_le_mul_of_nonneg_left (by nlinarith only [hx,hx']) hm
  have h₆ : θ v g^(2*n) = x^2 := by rw [mul_comm 2 n,pow_mul]
  have h₇ : 2^(2*n)*(M*exp (-κ*d))/v + M/g * θ v g^(2*n) ≤ (1/v+1/g)*M*x^2 := by
    rw [h₆]
    exact (add_le_add (div_le_div_of_nonneg_right h₃ hv.le) le_rfl).trans_eq (by ring)
  have h₈ : 0 ≤ (1/v + 1/g) := by positivity
  refine ⟨n,⟨?_,h₇.trans (le_trans ?_ h₄),?_⟩⟩
  · rw [h₆]
    apply le_trans _ h₄
    unfold Y
    linarith only [h₃,h₅,mul_nonneg h₈ (mul_nonneg hm hx.le)]
  · unfold Y
    linarith only [mul_le_mul_of_nonneg_left h₅ h₈,mul_nonneg hm hx.le]
  · apply (add_le_add (mul_le_mul_of_nonneg_right h₇ (inv_pos.mpr hx).le) le_rfl).trans
    apply le_trans _ h₄
    change (1/v+1/g)*M*x^2*x⁻¹ + M/x⁻¹ ≤ _
    rw [div_inv_eq_mul,mul_assoc _ (x^2),pow_two,mul_assoc x, mul_inv_cancel₀ hx.ne',mul_one]
    unfold Y
    linarith only [mul_nonneg hm hx.le]


variable {ι : Type*} {s : Finset ι} {w z : ι → ℝ}
  (hv : 0 < v) (hg : 0 < g) (hk : 0 < κ) (hd : 0 ≤ d) (hm : 0 ≤ M)
  (mass : ∑ i ∈ s, |z i| ≤ M)

def LR (v κ d M : ℝ) (f : ℝ → ℝ) :=
  ∀ t, 0 ≤ t → |f t| ≤ M*exp (-κ*d)*exp (v*t)

include hv hg hk hd hm mass

theorem zero_frequency [DecidableEq ι] {o : ι} (ho : o ∈ s) (hz : w o = 0)
    (gap : ∀ i ∈ s, i ≠ o → g ≤ w i) (h : LR v κ d M (cosine s w z)) :
    |z o| ≤ attenuation v g κ d*M := by
  obtain ⟨n,hn⟩ := budget hv hg hk hd hm
  rw [cosine_eq] at h
  have hi := isolate hv hg (show 0 ≤ M*exp (-κ*d) by positivity) ho hz gap
    (M := M) (b := fun i ↦ (z i:ℂ)) (by simpa [Complex.norm_real] using mass) h (2*n)
  exact hi.trans hn.ground

variable (gap : ∀ i ∈ s, g ≤ w i) (h : LR v κ d M (sine s w z))
include gap h

theorem exponential_response :
    |∑ i ∈ s, z i / w i| ≤ attenuation v g κ d*M := by
  obtain ⟨n,hn⟩ := budget hv hg hk hd hm
  exact (response hv hg (by positivity) gap mass h (2*n)).trans hn.response

theorem exponential_clustering (first : ∑ i ∈ s, |z i| * w i ≤ M) :
    |∑ i ∈ s, z i| ≤ attenuation v g κ d*M := by
  obtain ⟨n,hn⟩ := budget hv hg hk hd hm
  have hp := theta_pos hv g
  exact (cluster hv hg (by positivity) gap mass h first
    (show 0 < (θ v g^n)⁻¹ by positivity) (2*n)).trans hn.density

end Laughlin.Pole
