import Laughlin.CutBasis

/-! # Uniqueness of the one-body space from the residual degree -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}

def combine (V : Fin n → Fin m → ℂ) : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun x := ∑ i, x i • V i
  map_add' _ _ := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_sum,smul_smul]

theorem combined (U : Fin n → Fin (q+1) → ℂ) (x : Fin n → ℂ) (r : Pair) :
    form (combine U x) r = ∑ i, conj (x i) * form (U i) r :=
  dot_left ..

theorem coordinates_unique (U : Fin n → Fin (q+1) → ℂ)
    (hu : ∀ i j, dot (U i) (U j) = if i = j then 1 else 0) :
    Function.Injective (combine U) := by
  intro v w he
  funext i
  have hf := congrArg (dot (U i)) he
  change dot _ (∑ j, v j • U j) = dot _ (∑ j, w j • U j) at hf
  simpa [dot_right,hu] using hf

theorem spanning (U : Fin (q-m+1) → Fin (q+1) → ℂ)
    (hu : ∀ i j, dot (U i) (U j) = if i = j then 1 else 0)
    (he : ∀ i, Allowed A (U i)) (hv : Allowed A v) :
    ∃ x, combine U x = v := by
  choose W hW using he
  have hf (x r) : form (combine U x) r = factors A r * form (combine W x) r := by
    rw [combined,combined,mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [hW,mul_left_comm]
  have hi : Function.Injective (combine W) := by
    intro x y h
    exact coordinates_unique U hu (recover fun r ↦ by rw [hf,hf,h])
  obtain ⟨w,hw⟩ := hv
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi w
  exact ⟨x,recover fun r ↦ by rw [hf,hw,hx]⟩

end Laughlin.Occupied.Cut
