import Laughlin.FockSpan

/-! # Moving an electron to the front of the Laughlin polynomial -/
noncomputable section
namespace Laughlin.Transport.Orbital.Interpolation
open Chart Polynomial Finset Function
variable {n m q k i : ℕ} {P : Polynomial ℂ} {z x : ℂ} {y : Config n} {a : Config m}

def holes3 (a : Config m) (z : ℂ) : Config (m+3) := Fin.cons z (Fin.cons z (Fin.cons z a))

theorem extra (a : Config m) (z t : ℂ) :
    (holes (holes3 a z)).eval t = (t-z)^3 * (holes a).eval t := by
  simp only [holes,holes3,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,eval_mul,eval_sub,
    eval_X,eval_C]
  ring

theorem prepend (a : Config m) (z : ℂ) (y : Config n) :
    wave a (Fin.cons z y) = (holes a).eval z * wave (holes3 a z) y := by
  simp only [wave,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    ↓reduceIte,(show ∀ i : Fin n, 0 < i.succ from fun i ↦ Nat.zero_lt_succ i.val),not_lt.mpr (Fin.zero_le _),Fin.succ_lt_succ_iff,
    one_mul,extra,prod_mul_distrib]
  ring

theorem flip (a : Config m) (z t : ℂ) (y : Config n) :
    wave a (Fin.cons z (Fin.cons t y)) = - wave a (Fin.cons t (Fin.cons z y)) := by
  have he : wave (holes3 (holes3 a z) t) y = wave (holes3 (holes3 a t) z) y := by
    have hh (b : ℂ) : (holes (holes3 (holes3 a z) t)).eval b =
        (holes (holes3 (holes3 a t) z)).eval b := by simp only [extra]; ring
    simp only [wave,hh]
  rw [prepend,prepend,prepend a t,prepend,extra,extra,he]
  ring

end Laughlin.Transport.Orbital.Interpolation
