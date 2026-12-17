import Laughlin.ArcTotal

/-!
# A fixed curve controls the Hamiltonian uniformly in the particle number
-/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Chart Finset Real Set
variable {q n m : ℕ} {M L B : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {z : ℝ → Config m} {O : ℂ → Op E}

def Bound (z : ℝ → Config m) (A : ℝ) : Prop :=
  ∀ {q n : ℕ}, q ≤ 4*n → ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {O : ℂ → Op E}, TensorFields q O → ∀ H : Op E,
    Rates (fun t ↦ H + ∑ i, O (z t i)) (A*√n) (A*n)

theorem uniform (hz : ∀ i, ContDiff ℝ 2 (fun t ↦ z t i)) : ∃ A : ℝ, 0 < A ∧ Bound z A := by
  choose G hG using fun i ↦ bounded (parallel_smooth (regular (hz i)))
  let b := ∑ i, 2*G i
  let c := ∑ i, (4*G i + 2*G i^2)
  have hg (i) := zero_lt_one.trans_le (hG i).large
  have hb : 0 ≤ b := sum_nonneg fun i _ ↦ by have := hg i; positivity
  have hc : 0 ≤ c := sum_nonneg fun i _ ↦ by have := hg i; positivity
  refine ⟨2*b + 4*c + 1,by positivity,?_⟩
  intro q n hq E _ _ O T H
  have hd : (q:ℝ) ≤ 4*n := by exact_mod_cast hq
  have he : √q ≤ 2*√n := sqrt_le_iff.mpr ⟨by positivity,by
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]; linarith⟩
  have hr := Rates.total (fun i ↦ occupancy T (hz i) (hG i)) H
  simp only [← sum_mul] at hr
  apply hr.weaken
  · refine (mul_le_mul_of_nonneg_left he hb).trans ?_
    rw [← mul_assoc,mul_comm b]
    exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left hd hc).trans ?_
  rw [← mul_assoc,mul_comm c]
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end Laughlin.Spin.Arc
