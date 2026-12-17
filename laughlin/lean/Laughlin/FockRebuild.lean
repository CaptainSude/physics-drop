import Laughlin.FockSign

/-! # Reconstructing a Laughlin polynomial from its one-electron restrictions -/
noncomputable section
namespace Laughlin.Transport.Orbital.Interpolation
open Chart Polynomial Finset Function
variable {n m q k i : ℕ} {P : Polynomial ℂ} {z x : ℂ} {y : Config n} {a : Config m}

def insertElectron (f : Config n → ℂ) : (ℂ → ℂ) →ₗ[ℂ] (Config (n+1) → ℂ) where
  toFun p y := ∑ i, (-1:ℂ)^i.val * p (y i) * f (i.removeNth y)
  map_add' p q := by
    funext y
    simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  map_smul' r p := by
    funext y
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

def restriction (a : Config m) (z : ℂ) (y : Config n) :=
  wave a (Fin.cons z y)

theorem sample (a : Config m) (h : flux (n+1) m ≤ q) (y : Config (n+1)) (i : Fin (n+1)) :
    (∑ j : Fin (q+1), (-1:ℂ)^i.val * (basis q j).eval (y i) *
      restriction a (node q j) (i.removeNth y)) = wave a y := by
  obtain ⟨P,hp,he⟩ := wave_admissible a y i
  have hh := congrArg (Polynomial.eval (y i)) (interpolate (hp.1.trans h))
  have hd := he (y i)
  rw [update_eq_self] at hd
  rw [hd,hh,eval_finset_sum]
  apply sum_congr rfl
  intro j _
  rw [restriction,eval_mul,eval_C,← he,← replace]
  ring

theorem reconstruct (a : Config m) (h : flux (n+1) m ≤ q) :
    (∑ j : Fin (q+1), insertElectron (restriction a (n:=n) (node q j))
      (fun t ↦ (basis q j).eval t)) =
      (↑(n+1:ℕ):ℂ) • (wave a : Config (n+1) → ℂ) := by
  funext y
  simp only [insertElectron,sum_apply,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp_rw [sample a h y]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end Laughlin.Transport.Orbital.Interpolation
