import Laughlin.PluralRead
import Laughlin.ExcessFlux

/-! # A cubic divisor kills the relative derivative, at any excess flux -/
noncomputable section
namespace Laughlin.Transport.Orbital
open Chart Function Polynomial
variable {n m : ℕ}

theorem extra_collision {p : Config m} {q : ℕ} {V : Config (n+2) → ℂ}
    (h : Extra p q V) (z : ℂ) (y : Config n) :
    HasDerivAt (fun t : ℝ ↦ V (Fin.cons (z+t) (Fin.cons z y))) 0 0 := by
  let x : Config (n+2) := Fin.cons z (Fin.cons z y)
  obtain ⟨P,_,hP,_,he⟩ := h x 0
  have hh (t : ℝ) : V (Fin.cons (z+t) (Fin.cons z y)) = P.eval (z+t) := by
    have h := he (z+t)
    rw [show x = _ from rfl,Fin.update_cons_zero] at h
    exact h
  have hd : P.derivative.eval z = 0 := by
    obtain ⟨Q,hq⟩ := hP (Fin.succ 0) (Fin.succ_ne_zero _)
    have hx : x (Fin.succ 0) = z := by simp [x]
    rw [hq,hx,derivative_mul,derivative_pow]
    simp
  simp_rw [hh]
  simpa only [Complex.ofReal_zero,add_zero,hd] using horizontal P z 0

end Laughlin.Transport.Orbital

