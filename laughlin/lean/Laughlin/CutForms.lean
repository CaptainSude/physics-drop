import Laughlin.CutAdapt

/-! # Sections as binary forms and the intrinsic multiplicity condition -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}

def form (u : Fin (q+1) → ℂ) (r : Pair) := dot u (curve q r)

def factors (A : Fin m → Pair) (r : Pair) := ∏ i, cross (A i) r

/-- Repetition in the list contributes one complete linear factor each time. -/
def Allowed (A : Fin m → Pair) (u : Fin (q+1) → ℂ) : Prop :=
  ∃ w : Fin (q-m+1) → ℂ, ∀ r, form u r = factors A r * form w r

theorem recover (he : ∀ r, form u r = form v r) : u = v := by
  have h (a : Fin (q+1) → ℂ) (r) : form a r = evaluate (fun i ↦ conj (a i)) r :=
    by simp only [form,dot,evaluate,smul_eq_mul,mul_comm]
  simp_rw [h] at he
  exact funext fun i ↦ (starRingEnd ℂ).injective
    (congrFun (unique_coefficients _ _ he) i)

theorem scale_form (c : ℂ) (u : Fin (q+1) → ℂ) (r : Pair) :
    form (conj c • u) r = c * form u r := by
  simp only [form,dot,Pi.smul_apply,smul_eq_mul,map_mul,starRingEnd_self_apply,mul_sum,mul_assoc]

theorem continuous_form (u : Fin (q+1) → ℂ) : Continuous (form u) := by
  unfold form dot
  simp_rw [curve_value,mono]
  fun_prop

theorem continuous_factors (A : Fin m → Pair) : Continuous (factors A) := by
  unfold factors cross
  fun_prop

theorem at_label (hu : Allowed A u) (i : Fin m) : form u (A i) = 0 := by
  obtain ⟨w,he⟩ := hu
  rw [he,factors,prod_eq_zero (mem_univ i) (by simp [cross,mul_comm]),zero_mul]

end Laughlin.Occupied.Cut
