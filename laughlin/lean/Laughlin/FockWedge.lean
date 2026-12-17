import Laughlin.FockAnnihilate

/-! # Expansion of the alternating insertion along its first coordinate -/
noncomputable section
namespace Laughlin.Transport.Orbital.Interpolation
open Chart Polynomial Finset Function
variable {n m q k i : ℕ} {P : Polynomial ℂ} {z x : ℂ} {y : Config n} {a : Config m}

theorem at_zero (f : Config 0 → ℂ) (p : ℂ → ℂ) (y : Config 1) :
    insertElectron f p y = p (y 0) * f (Fin.tail y) := by
  simp [insertElectron]

theorem at_next (f : Config (n+1) → ℂ) (p : ℂ → ℂ) (y : Config (n+2)) :
    insertElectron f p y = p (y 0) * f (Fin.tail y) -
      insertElectron (fun x ↦ f (Fin.cons (y 0) x)) p (Fin.tail y) := by
  simp only [insertElectron,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.removeNth_zero,Fin.val_succ,
    pow_succ,mul_neg_one,neg_mul,reduce,sum_neg_distrib,sub_eq_add_neg]
  rfl

end Laughlin.Transport.Orbital.Interpolation
