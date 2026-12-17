import Laughlin.PowerEnergy

/-! # Complex polarization and adjoints for the two spinor coordinates -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
variable {i₁ i₂ : Fin (q+1)}
namespace Turn
variable (A : Turn)
local notation "br" => Transport.Orbital.inner

theorem square (r : Pair) : br r r = (↑(‖r false‖^2 + ‖r true‖^2):ℂ) := by
  simp only [Transport.Orbital.inner,mul_comm (conj _) _,Complex.mul_conj,← Complex.sq_norm,
    Complex.ofReal_add]

theorem add (r s : Pair) : br (r+s) (r+s) = br r r + br s s + (br r s + br s r) := by
  simp only [Transport.Orbital.inner,Pi.add_apply,map_add]
  ring

theorem first (r s : Pair) (c : ℂ) : br (c • r) s = conj c * br r s := by
  simp only [Transport.Orbital.inner,Pi.smul_apply,smul_eq_mul,map_mul]
  ring

theorem second (r s : Pair) (c : ℂ) : br r (c • s) = c * br r s := by
  simp only [Transport.Orbital.inner,Pi.smul_apply,smul_eq_mul]
  ring

theorem polar (f : Pair →ₗ[ℂ] Pair) (h : ∀ x, br (f x) (f x) = br x x) (x y : Pair) :
    br (f x) (f y) = br x y := by
  have he (r s : Pair) : br (f r) (f s) + br (f s) (f r) = br r s + br s r := by
    have hf := h (r+s)
    rw [map_add,add,add,h,h] at hf
    exact add_left_cancel hf
  have hi := he (Complex.I • x) y
  rw [map_smul,first,second,first,second,Complex.conj_I] at hi
  apply mul_left_cancel₀ (show (2:ℂ)*Complex.I ≠ 0 from mul_ne_zero (by norm_num) Complex.I_ne_zero)
  linear_combination Complex.I * (he x y) - hi

def compose (C : Turn) : Turn where
  f := A.f.comp C.f
  metric r s := (A.metric ..).trans (C.metric r s)

def adjoint : Pair →ₗ[ℂ] Pair where
  toFun x := pair (br (A.f left) x) (br (A.f right) x)
  map_add' x y := by
    funext b
    cases b <;> simp [pair,Transport.Orbital.inner,mul_add] <;> ring
  map_smul' z x := by
    funext b
    cases b <;> simp [pair,second]

theorem recover (r : Pair) : A.adjoint (A.f r) = r := by
  change pair _ _ = _
  rw [A.metric,A.metric]
  funext b
  cases b <;> simp [pair,Transport.Orbital.inner,left,right]

theorem onto : Function.Surjective A.f :=
  LinearMap.surjective_of_injective (Function.LeftInverse.injective A.recover)

def back : Turn where
  f := A.adjoint
  metric r s := by
    obtain ⟨u,rfl⟩ := A.onto r
    obtain ⟨v,rfl⟩ := A.onto s
    rw [recover,recover,A.metric]

theorem back_apply (r : Pair) : A.back.f (A.f r) = r := A.recover r

end Turn
end Laughlin.Occupied
