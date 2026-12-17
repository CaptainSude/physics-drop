import Laughlin.TracerDegree

/-! # A quotient which cannot depend on any tracer coordinate -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset Function Polynomial
variable {n m : ℕ} {p : Config m} {x y : Config n}
  {U : Config m → Config n → ℂ}
variable {r : Config m → ℂ}

theorem exhausted (P : Polynomial ℂ) (hx : Injective x)
    (hd : P.natDegree ≤ n) (hz : ∀ j, P.eval (x j) = 0) :
    ∃ a, ∀ t, P.eval t = a * (holes x).eval t := by
  obtain ⟨Q,h⟩ := holes_dvd hx P hz
  by_cases hQ : Q = 0
  · exact ⟨0,by simp [h,hQ]⟩
  have hh : holes x ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
  rw [h,natDegree_mul hh hQ,holes_degree] at hd
  have hd' : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0,fun t ↦ ?_⟩
  rw [h,eval_mul,mul_comm]
  exact congrArg (· * (holes x).eval t)
    ((congrArg (Polynomial.eval t) (eq_C_of_natDegree_eq_zero hd')).trans eval_C)

theorem quotient_step (hu : Lowest U) (hr : ∀ p y, U p y = r p * wave p y)
    (p : Config m) (i : Fin m) (t : ℂ) : r p = r (update p i t) := by
  obtain ⟨x,hx,h⟩ := exists_regular (n := n) (Fin.cons t p)
  have hy : Chart.regular p x := ⟨hx,fun j k ↦ by simpa using h j k.succ⟩
  have hz : Chart.regular (update p i t) x := by
    refine ⟨hx,fun j k ↦ ?_⟩
    by_cases e : k = i
    · rw [e,update_self]
      simpa using h j 0
    rw [update_of_ne e]
    exact hy.2 j k
  obtain ⟨P,hd,he⟩ := hu x p i
  dsimp only at he
  obtain ⟨a,ha⟩ := tracer_slice p x i
  have hzero (j) : P.eval (x j) = 0 := by
    rw [← he,hr,ha,holes,eval_prod,prod_eq_zero (mem_univ j) (by simp),mul_zero,mul_zero]
  obtain ⟨b,hb⟩ := exhausted P hx hd hzero
  have step (u : ℂ) (hn : Chart.regular (update p i u) x) :
      r (update p i u) * a = b := by
    have hne := wave_ne hn
    rw [ha] at hne
    apply mul_right_cancel₀ (right_ne_zero_of_mul hne)
    rw [mul_assoc,← ha,← hr,← hb]
    exact he u
  have he' := step (p i) (by rwa [update_eq_self])
  rw [update_eq_self] at he'
  have hn := wave_ne hy
  have hf := ha (p i)
  rw [update_eq_self] at hf
  exact mul_right_cancel₀ (left_ne_zero_of_mul (hf ▸ hn)) (he'.trans (step t hz).symm)

end Laughlin.Occupied.Mobile
