import Laughlin.TurnMetric

/-! # Changing the pole of a spinor chart by a single unitary and pointwise phases -/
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

theorem unit_conj {c : ℂ} (hc : ‖c‖ = 1) : conj c * c = 1 := by
  rw [mul_comm,Complex.mul_conj,← Complex.sq_norm,hc,one_pow,Complex.ofReal_one]

theorem ray_unit (x : X) : br (ray B o x) (ray B o x) = 1 := by
  rw [square]
  exact_mod_cast B.unitSpin o x

def spin (r : Pair) (c : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun s := pair (br r s) (c * br (mate r) s)
  map_add' x y := by
    funext b
    cases b <;> simp [pair,Transport.Orbital.inner,mul_add] <;> ring
  map_smul' z x := by
    funext b
    cases b <;> simp [pair,second,mul_left_comm c z]

theorem spin_metric (r : Pair) (c : ℂ) (hc : ‖c‖ = 1) (x y : Pair) :
    br (spin r c x) (spin r c y) = br r r * br x y := by
  change br (pair _ _) (pair _ _) = _
  simp only [Transport.Orbital.inner,pair,mate,map_mul,map_neg,starRingEnd_self_apply,
    map_add,↓reduceIte,Bool.false_eq_true]
  linear_combination
    (-conj (r true) * conj (x false) + conj (r false) * conj (x true)) *
    (-(r true) * y false + r false * y true) * (unit_conj hc)

def aligned (r : Pair) (hr : br r r = 1) (c : ℂ) (hc : ‖c‖ = 1) : Turn where
  f := spin r c
  metric x y := by rw [spin_metric _ _ hc,hr,one_mul]

theorem repole (a : X) : ∃ C : Turn, ∀ x, ∃ c : ℂ, ‖c‖ = 1 ∧
    C.f (ray B a x) = c • ray B o x := by
  obtain ⟨u,hu,hw,hd⟩ := B.transition a o
  have hc : ‖conj (u o)^2‖ = 1 := by rw [norm_pow,RCLike.norm_conj,hu,one_pow]
  refine ⟨aligned _ (ray_unit B a o) _ hc, fun x ↦ ⟨conj (u o)*u x,?_,?_⟩⟩
  · rw [norm_mul,RCLike.norm_conj,hu,hu,one_mul]
  change pair _ _ = _
  rw [same,swapped,hd,hw]
  funext b
  cases b <;> simp [pair,Sphere.dot,Sphere.wedge,Transport.Orbital.ray,B.center_h]
  linear_combination (conj (u o) * u x * B.v o x) * unit_conj (hu o)

end Turn
end Laughlin.Occupied
