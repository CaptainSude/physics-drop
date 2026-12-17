import Laughlin.TracerQuotient

/-! # One scalar for the whole configuration space -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset Function Polynomial
variable {n m : ℕ} {p : Config m} {x y : Config n}
  {U : Config m → Config n → ℂ}

theorem independent (f : Config m → ℂ)
    (h : ∀ x i t, f x = f (update x i t)) (p q : Config m) : f p = f q := by
  suffices ∀ s : Finset (Fin m), ∀ a, (∀ i ∉ s, a i = q i) → f a = f q from
    this univ p (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    exact congrArg f (funext fun i ↦ ha i (by simp))
  | @insert i s hi ih =>
    intro a ha
    refine (h a i (q i)).trans (ih _ fun j hj ↦ ?_)
    by_cases e : j = i
    · rw [e,update_self]
    rw [update_of_ne e]
    exact ha _ (by simp [e,hj])

theorem proportional (hu : Lowest U)
    (h : ∀ a x y, U a x * wave a y = U a y * wave a x) :
    ∃! c : ℂ, ∀ p y, U p y = c * wave p y := by
  have he (p : Config m) : ∃ c : ℂ, ∀ y, U p y = c * wave p y := by
    obtain ⟨x,hx⟩ := exists_regular (n := n) p
    refine ⟨U p x / wave p x,fun y ↦ ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff (wave_ne hx),h]
  choose r hr using he
  refine ⟨r 0,fun p y ↦ (hr p y).trans ?_,fun c hc ↦ ?_⟩
  · rw [independent r (quotient_step hu hr) p 0]
  obtain ⟨y,hy⟩ := exists_regular (n := n) (0 : Config m)
  exact mul_right_cancel₀ (wave_ne hy) ((hc 0 y).symm.trans (hr 0 y))

end Laughlin.Occupied.Mobile
