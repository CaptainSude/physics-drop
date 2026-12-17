import Laughlin.FockPrepend

/-! # The sign from removing a specified electron -/
noncomputable section
namespace Laughlin.Transport.Orbital.Interpolation
open Chart Polynomial Finset Function
variable {n m q k i : ℕ} {P : Polynomial ℂ} {z x : ℂ} {y : Config n} {a : Config m}

theorem reduce (i : Fin (n+1)) (y : Config (n+2)) :
    i.succ.removeNth y = Fin.cons (y 0) (i.removeNth (Fin.tail y)) := by
  rw [← erased_tail,← Fin.cons_self_tail (i.succ.removeNth y)] -- reconstruct the deleted tuple
  simp only [Fin.tail_cons,Fin.removeNth_apply,Fin.succ_succAbove_zero]

theorem move (a : Config m) (y : Config (n+1)) (i : Fin (n+1)) :
    (-1:ℂ)^i.val * wave a (Fin.cons (y i) (i.removeNth y)) = wave a y := by
  induction n generalizing m with
  | zero =>
    have : i = 0 := by omega
    simp only [this,Fin.val_zero,pow_zero,one_mul,Fin.removeNth_zero,Fin.cons_self_tail]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [Fin.val_zero,pow_zero,one_mul,Fin.removeNth_zero,Fin.cons_self_tail]
    | succ i =>
      rw [reduce,flip,Fin.val_succ,pow_succ,mul_neg_one,neg_mul_neg,
        prepend,mul_left_comm]
      have he := ih (holes3 a (y 0)) (Fin.tail y) i
      change (-1 : ℂ)^i.val * wave _ (Fin.cons (y i.succ) _) = _ at he
      rw [he,← prepend,Fin.cons_self_tail]

theorem replace (a : Config m) (y : Config (n+1)) (i : Fin (n+1)) (z : ℂ) :
    (-1:ℂ)^i.val * wave a (Fin.cons z (i.removeNth y)) = wave a (update y i z) := by
  simpa only [update_self,Fin.removeNth_update] using move a (update y i z) i

end Laughlin.Transport.Orbital.Interpolation
