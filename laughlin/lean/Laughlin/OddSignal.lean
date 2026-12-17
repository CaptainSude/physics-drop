import Laughlin.Signals

/-! # Real-time fermionic anticommutators and the free filter -/
noncomputable section
namespace Laughlin.Transport
open Real Finset Resolution
open scoped RealInnerProductSpace

variable {E α ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] {K : ℝ}
  {M : Electronic E ι K} {S : Resolution α M.H M.Z}

def lower (M : Electronic E ι K) (i : ι) : Op E := (M.C i).toContinuousLinearMap
def raise (M : Electronic E ι K) (i : ι) : Op E := (M.create i).toContinuousLinearMap

namespace Flow
variable (U : Flow S) {y : E}

theorem pair (t : ℝ) (i j : ι) (x) (hy : y ∈ M.Z) :
    ⟪x,plus (lower M i) (U.τ t (raise M j)) y⟫ =
      ⟪M.create i x,U.Q t (M.create j y)⟫ + ⟪x,U.Q t (M.create j (M.C i y))⟫ := by
  rw [plus,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    U.action,U.action,U.ground _ hy,inner_add_right]
  change ⟪x,M.C i (U.Q t (M.create j y))⟫ + ⟪x,U.Q t (M.create j (U.Q (-t) (M.C i y)))⟫ = _
  rw [U.ground _ (M.preserve i _ hy)]
  rw [real_inner_comm _ x, M.adj,real_inner_comm _ (M.create i x)]

theorem cosine_signal (t : ℝ) (i j : ι) (x) (hy : y ∈ M.Z) :
    ⟪x,plus (lower M i) (U.τ t (raise M j)) y⟫ +
    ⟪x,plus (lower M i) (U.τ (-t) (raise M j)) y⟫ =
    2 * Pole.cosine univ S.ω (M.gradedAtom S i j x y) t := by
  rw [U.pair _ _ _ _ hy,U.pair _ _ _ _ hy,add_add_add_comm,U.even,U.even]
  simp only [Pole.cosine,Electronic.gradedAtom,add_mul,sum_add_distrib,mul_add]

theorem cosine_bound (t : ℝ) (i j : ι) (x) (hy : y ∈ M.Z) {c : ℝ}
    (hp : ‖plus (lower M i) (U.τ t (raise M j))‖ ≤ c)
    (hn : ‖plus (lower M i) (U.τ (-t) (raise M j))‖ ≤ c) :
    |Pole.cosine univ S.ω (M.gradedAtom S i j x y) t| ≤ c * (‖x‖ * ‖y‖) := by
  have h (X : Op E) (hh : ‖X‖ ≤ c) : |⟪x,X y⟫| ≤ c * (‖x‖ * ‖y‖) :=
    (matrix_bound x y X).trans (mul_le_mul_of_nonneg_right hh (by positivity))
  have he := (abs_add_le _ _).trans (add_le_add (h _ hp) (h _ hn))
  rw [U.cosine_signal _ _ _ _ hy,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith only [he]

theorem graded {b : Cone} {D : ℝ}
    (ht : ∀ i j, i ≠ j → ∀ t, ‖plus (lower M i) (U.τ t (raise M j))‖ ≤
      b.C*exp (-b.κ*D)*exp (b.v*|t|)) :
    M.Graded S b D := by
  intro i j hn x y hy t ht'
  have h₁ := ht i j hn t
  have h₂ := ht i j hn (-t)
  rw [abs_neg] at h₂
  have hh := U.cosine_bound t i j x hy h₁ h₂
  rw [abs_of_nonneg ht'] at hh
  exact hh.trans_eq (by ring)

end Flow
end Laughlin.Transport
