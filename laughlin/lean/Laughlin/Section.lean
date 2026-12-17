import Laughlin.WeakSmooth
import Laughlin.Gauge

/-!
# The complex differential of the Laughlin section

In a realification the complex structure acts by J. The polynomial
formula implies the Cauchy–Riemann identity even when evaluated at a
zero of the section in electron coordinates.
-/
noncomputable section
namespace Laughlin.Chart
open Finset Complex

variable {n m : ℕ} {z : ℝ → Config m} {t : ℝ} {v : Config m}

def rotate (v : Config m) : Config m := fun i ↦ I * v i
def velocity (z : ℝ → Config m) (v : Config m) (t : ℝ) :=
  ∀ i, HasDerivAt (fun u ↦ z u i) (v i) t

def dhole (a v : Config m) (w : ℂ) :=
  ∑ b, (∏ j ∈ univ.erase b, (w - a j)) * (-v b)

def dwave (a v : Config m) (x : Config n) :=
  (∏ i, ∏ j, if i < j then (x j - x i)^3 else 1) *
    ∑ i, (∏ k ∈ univ.erase i, (holes a).eval (x k)) * dhole a v (x i)

theorem dhole_at (h : velocity z v t) (w : ℂ) :
    HasDerivAt (fun u ↦ (holes (z u)).eval w) (dhole (z t) v w) t := by
  simp only [holes,Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
  exact HasDerivAt.fun_finset_prod (f := fun i u ↦ w-z u i) (f' := fun i ↦ -v i)
    (fun i _ ↦ (h i).const_sub w)

theorem dwave_at (h : velocity z v t) (x : Config n) :
    HasDerivAt (fun u ↦ wave (z u) x) (dwave (z t) v x) t :=
  (HasDerivAt.fun_finset_prod (u := univ) (f := fun i u ↦ (holes (z u)).eval (x i))
    (f' := fun i ↦ dhole (z t) v (x i)) (fun i _ ↦ dhole_at h (x i))).const_mul _

theorem rotate_dwave (a v : Config m) (x : Config n) :
    dwave a (rotate v) x = I * dwave a v x := by
  unfold dwave
  rw [mul_left_comm I]
  congr 1
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm I]
  congr 1
  unfold dhole
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ ↦ by unfold rotate; ring

theorem wave_perm (a : Config m) (x : Config n) (e : Equiv.Perm (Fin m)) :
    wave (a ∘ e) x = wave a x := by
  have he : holes (a ∘ e) = holes a :=
    Equiv.prod_comp e (fun i ↦ Polynomial.X - Polynomial.C (a i))
  rw [wave,wave,he]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Submodule ℝ E} {J : E →L[ℝ] E}

structure Section (V : Submodule ℝ E) (J : E →L[ℝ] E) (n m : ℕ) where
  read : Config n → V →ₗ[ℝ] ℂ
  faithful : ∀ x y, (∀ b, read b x = read b y) → x = y
  stable : ∀ x : V, J x ∈ V
  imaginary : ∀ b (x : V), read b ⟨J x,stable x⟩ = I * read b x
  f : Config m → V
  section_eq : ∀ a x, read x (f a) = wave a x

namespace Section
variable (S : Section V J n m)

def vector (a : Config m) : E := S.f a

theorem symmetric (a : Config m) (e : Equiv.Perm (Fin m)) : S.vector (a ∘ e) = S.vector a := by
  have h := S.faithful (S.f (a ∘ e)) (S.f a)
    (fun b ↦ by rw [S.section_eq,S.section_eq,wave_perm])
  exact congrArg Subtype.val h

variable [FiniteDimensional ℝ E]

theorem smooth (h : velocity z v t) : DifferentiableAt ℝ (S.f ∘ z) t := by
  apply from_complex S.read
  · intro x hx
    exact S.faithful _ _ fun i ↦ by rw [hx,map_zero]
  intro x
  simp only [Function.comp_apply,S.section_eq]
  exact (dwave_at h x).differentiableAt

theorem evaluate (h : velocity z v t) (x : Config n) :
    S.read x (deriv (S.f ∘ z) t) = dwave (z t) v x := by
  have he := (S.read x).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (S.smooth h).hasDerivAt
  have heq : (S.read x).toContinuousLinearMap ∘ (S.f ∘ z) = (fun u ↦ wave (z u) x) :=
    funext fun _ ↦ S.section_eq ..
  rw [heq] at he
  exact he.unique (dwave_at h x)

theorem differentiate (h : velocity z v t) :
    HasDerivAt (fun u ↦ S.vector (z u)) (↑(deriv (S.f ∘ z) t) : E) t :=
  V.subtypeL.hasFDerivAt.comp_hasDerivAt t (S.smooth h).hasDerivAt

theorem cauchy_riemann {a : ℝ → Config m} {r : ℝ}
    (h : velocity z v t) (ha : velocity a (rotate v) r) (he : a r = z t) :
    HasDerivAt (fun u ↦ S.vector (a u)) (J ((deriv (S.f ∘ z) t) : V)) r := by
  refine (S.differentiate ha).congr_deriv ?_
  have he' : deriv (S.f ∘ a) r =
      ⟨J ((deriv (S.f ∘ z) t) : V),S.stable _⟩ := by
    apply S.faithful
    intro x
    rw [S.imaginary,S.evaluate ha,S.evaluate h,he,rotate_dwave]
  exact congrArg Subtype.val he'

end Section
end Laughlin.Chart
