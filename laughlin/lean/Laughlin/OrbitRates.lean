import Laughlin.TwoRates

/-!
# First and second derivatives of the microscopic Hamiltonian

The two spinor paths may have different angular rates. The bounds
hold in the whole Fock space and use flux q ≤ 4N.
-/
noncomputable section
namespace Laughlin.Spin
open Transport Real Braid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q n : ℕ}
  {O : ℂ → Op E}

theorem contraction.rates {T : Fields q E} (h : contraction T) (z : ℂ) {ω : ℝ}
    (hω : |ω| ≤ 8) :
    TwoRates (fun t ↦ T (centered q z ω t)) (8*√q) (128*q) := by
  have he : deriv (fun t ↦ T (centered q z ω t)) = fun t ↦ T (tangent q z ω t) :=
    funext fun t ↦ (field_deriv T z ω t).deriv
  refine ⟨fun t ↦ (field_deriv T z ω t).differentiableAt,?_,?_,?_⟩
  · rw [he]; exact fun t ↦ (field_second T z ω t).differentiableAt
  · rw [he]; exact fun t ↦ h.first z t hω
  intro t
  rw [he,(field_second T z ω t).deriv]
  exact h.accel z t hω

namespace TensorFields
variable (G : TensorFields q O)
include G

theorem rates (z : ℂ) {ω : ℝ} (hω : |ω| ≤ 8) :
    TwoRates (fun t ↦ O (orbit z ω t)) (16*√q) (384*q) := by
  have h := (G.up.rates z hω).mul (G.down.rates z hω)
    (fun t ↦ G.up.value z t ω) (fun t ↦ G.down.value z t ω)
  have he t : O (orbit z ω t) =
      G.b (centered q z ω t) * G.c (centered q z ω t) := by
    rw [show centered q z ω t = _ from funext (remove_phase z ω t)]
    exact G.occupation _ _ (by rw [norm_pow,phase_norm,one_pow])
  rw [show 2*(8*√q) = 16*√q by ring,
    show 2*(128*(q:ℝ))+2*(8*√q)^2 = 384*q by
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]; ring] at h
  simp_rw [he]
  exact h

def Circular (z : ℝ → Chart.Config 2) :=
  ∀ i, ∃ (u : ℂ) (ω : ℝ), |ω| ≤ 8 ∧ ∀ t, z t i = orbit u ω t

theorem two {z : ℝ → Chart.Config 2} (h : Circular z) (H : Op E) :
    TwoRates (fun t ↦ H+∑ i, O (z t i)) (32*√q) (768*q) := by
  have hr i : TwoRates (fun t ↦ O (z t i)) (16*√q) (384*q) := by
    obtain ⟨u,ω,hω,he⟩ := h i
    simp_rw [he]; exact G.rates u hω
  have hh := (hr 0).plus (hr 1) H
  rw [show 2*(16*√q) = 32*√q by ring,show 2*(384*(q:ℝ)) = 768*q by ring] at hh
  simp only [Fin.sum_univ_two]
  exact hh

theorem dynamics {z : ℝ → Chart.Config 2} (h : Circular z) {A : Dynamics.Motion E}
    (H : Op E) (he : ∀ t, A.H t = H+∑ i, O (z t i))
    (hq : q ≤ 4*n) {C : ℝ} (hc : 3072 ≤ C) (t : ℝ) :
    ‖A.dH t‖ ≤ C*√n ∧ ‖A.ddH t‖ ≤ C*n := by
  have hh := G.two h H
  rw [← funext he] at hh
  have hd : deriv A.H = A.dH := funext fun u ↦ (A.d₁ u).deriv
  rw [← (A.d₂ t).deriv,← hd]
  have h₁ : (q:ℝ) ≤ 4*n := by exact_mod_cast hq
  have h₂ : √q ≤ 2*√n := by
    exact Real.sqrt_le_iff.mpr ⟨by positivity,by
      rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]; linarith⟩
  exact ⟨(hh.speed t).trans (by linarith only [h₂,sqrt_nonneg (n:ℝ),
      mul_le_mul_of_nonneg_right hc (sqrt_nonneg (n:ℝ))]),
    (hh.accel t).trans (by linarith only [h₁,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)])⟩

end TensorFields
end Laughlin.Spin
