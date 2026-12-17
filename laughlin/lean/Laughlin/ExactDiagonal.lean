import Laughlin.ExactPoint

/-! # The first relative derivative of the Laughlin polynomial is zero -/
noncomputable section
namespace Laughlin.Transport.Orbital
open Chart Function Polynomial
variable {n m : ℕ}

theorem wave_collision (p : Config m) (z : ℂ) (y : Config n) :
    HasDerivAt (fun t : ℝ ↦ wave p (Fin.cons (z+t) (Fin.cons z y))) 0 0 := by
  let x : Config (n+2) := Fin.cons z (Fin.cons z y)
  obtain ⟨P,hP,he⟩ := wave_admissible p x 0
  have hh (t : ℝ) : wave p (Fin.cons (z+t) (Fin.cons z y)) = P.eval (z+t) := by
    have h := he (z+t)
    rw [show x = _ from rfl,Fin.update_cons_zero] at h
    exact h
  have hd : P.derivative.eval z = 0 := by
    obtain ⟨Q,hq⟩ := hP.2.1 (Fin.succ 0) (Fin.succ_ne_zero _)
    have hx : x (Fin.succ 0) = z := by simp [x]
    rw [hq,hx,derivative_mul,derivative_pow]
    simp
  simp_rw [hh]
  simpa only [Complex.ofReal_zero,add_zero,hd] using horizontal P z 0

end Laughlin.Transport.Orbital
