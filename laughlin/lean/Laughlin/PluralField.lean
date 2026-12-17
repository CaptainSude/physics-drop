import Laughlin.PluralPole

/-! # Multielectron evaluation using unnormalized spinors -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart
variable {p : Config m} {w : Space (q+1)}
variable {y : Fin n → Pair} {C : Turn}

def sampleAt (q : ℕ) : {n : ℕ} → (Fin n → Pair) → Space (q+1) →L[ℂ] ℂ
  | 0,_ => EuclideanSpace.proj (∅ : Occupation (q+1))
  | _+1,y => (sampleAt q (Fin.tail y)).comp (lower (curve q (y 0)))

theorem sample_succ (r : Fin (n+1) → Pair) (w : Space (q+1)) :
    sampleAt q r w = sampleAt q (Fin.tail r) (lower (curve q (r 0)) w) := rfl

theorem affine_sample (x : Config n) (w : Space (q+1)) :
    sampleAt q (sites x) w = chart _ n w x := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [sample_succ]
    exact ih (Fin.tail x) _

theorem rotated_sample (C : Turn) (r : Fin n → Pair) (w : Space (q+1)) :
    sampleAt q (C.f ∘ r) (C.Γ q w) = sampleAt q r w := by
  induction n generalizing w with
  | zero => exact (C.power q).Y_vacuum _
  | succ n ih =>
    rw [sample_succ,sample_succ,Function.comp_apply,← C.orbit]
    exact ih (Fin.tail r) _

theorem scaled_sample (t : Config n) (r : Fin n → Pair) (w : Space (q+1)) :
    sampleAt q (fun i ↦ t i • r i) w = (∏ i, t i ^ q) * sampleAt q r w := by
  induction n generalizing w with
  | zero => simp; rfl
  | succ n ih =>
    rw [sample_succ,sample_succ,curve_smul,lower_scale,ContinuousLinearMap.smul_apply,
      map_smul,smul_eq_mul,Fin.prod_univ_succ,mul_assoc]
    exact congrArg (t 0 ^ q * ·) (ih (Fin.tail t) (Fin.tail r) _)

end Laughlin.Occupied.Cut
