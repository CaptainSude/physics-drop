import Laughlin.TurnPole

/-! # Realizing a projective rotor by a differentiable unitary matrix -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)
namespace Turn
variable (A : Turn)
local notation "br" => Transport.Orbital.inner
variable {t : ℝ} (Q : Rotor t)

theorem proportional (r s : Pair) (hr : br r r = 1) (hs : br s s = 1)
    (h : cross r s = 0) : ∃ c : ℂ, ‖c‖ = 1 ∧ r = c • s := by
  have he : r = br s r • s := by
    unfold Transport.Orbital.inner at hs ⊢
    unfold cross at h
    funext b
    rw [Pi.smul_apply,smul_eq_mul]
    cases b
    · linear_combination -(r false)*hs + conj (s true) * h
    linear_combination -(r true)*hs - conj (s false) * h
  refine ⟨br s r,?_,he⟩
  have hh : conj (br s r) * br s r = 1 := by
    conv_rhs => rw [← hr]
    calc
      _ = br (br s r • s) (br s r • s) := by rw [first,second,hs,mul_one]
      _ = br r r := congrArg₂ _ he.symm he.symm
  rw [mul_comm,Complex.mul_conj,← Complex.sq_norm] at hh
  have hn : ‖br s r‖^2 = 1 := by exact_mod_cast hh
  nlinarith only [hn,norm_nonneg (br s r)]

def matrix (u : ℝ) : Pair →ₗ[ℂ] Pair where
  toFun r := pair (Q.first u (r false) (r true)) (Q.last u (r false) (r true))
  map_add' r s := by
    funext i
    cases i <;> simp [pair,Rotor.first,Rotor.last] <;> ring
  map_smul' c r := by
    funext i
    cases i <;> simp [pair,Rotor.first,Rotor.last] <;> ring

def rotor (u : ℝ) : Turn where
  f := matrix Q u
  metric := polar _ (fun x ↦ by
    rw [square,square]
    exact congrArg Complex.ofReal (Q.unitary u (x false) (x true)))

theorem rotor_start (r : Pair) : (rotor Q t).f r = r := by
  funext b
  change pair _ _ b = _
  cases b <;> simp [pair,Rotor.first,Rotor.last,Q.id₁,Q.id₂,Q.id₃,Q.id₄]

theorem motion (u : ℝ) (x y : X) (h : Q.carries B o u x y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (rotor Q u).f (ray B o x) = c • ray B o y := by
  refine proportional _ _ (by rw [metric,ray_unit]) (ray_unit B o y) ?_
  exact sub_eq_zero.mpr h

end Turn
end Laughlin.Occupied
