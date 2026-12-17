import Laughlin.PluralRotate

/-! # One rotation puts any finite list of nonzero spinors in the chart -/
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
open Sphere
local notation "br" => Transport.Orbital.inner

theorem choose_direction (h : ∀ i, A i ≠ 0) :
    ∃ t : ℂ, ∀ i, br (site t) (A i) ≠ 0 := by
  obtain ⟨z,hz⟩ := (Set.finite_range (fun i ↦ -(A i false) / A i true)).exists_notMem
  refine ⟨conj z,fun i he ↦ ?_⟩
  change conj (1:ℂ)*A i false + conj (conj z)*A i true = 0 at he
  rw [map_one,one_mul,starRingEnd_self_apply] at he
  by_cases ha : A i true = 0
  · rw [ha,mul_zero,add_zero] at he
    apply h i
    funext b
    cases b
    · exact he
    exact ha
  exact hz ⟨i,(div_eq_iff ha).mpr (by linear_combination -he)⟩

def direction (t : ℂ) := (normFactor t:ℂ)⁻¹ • site t

theorem direction_length (t : ℂ) : br (direction t) (direction t) = 1 := by
  have ht := Complex.ofReal_ne_zero.mpr (Stereo.positive t).ne'
  rw [direction,Turn.first,Turn.second,Turn.square,map_inv₀,Complex.conj_ofReal]
  simp only [site,Turn.pair,Bool.false_eq_true,↓reduceIte,norm_one,one_pow,
    ← Stereo.power,Complex.ofReal_pow]
  field_simp

theorem finite_chart (h : ∀ i, A i ≠ 0) :
    ∃ (C : Turn) (p : Config m) (z : Config m), (∀ i, z i ≠ 0) ∧
      ∀ i, C.f (A i) = z i • sites p i := by
  obtain ⟨t,ht⟩ := choose_direction h
  let C := Turn.aligned _ (direction_length t) 1 norm_one
  have he (i) : C.f (A i) false ≠ 0 := by
    change br (direction t) (A i) ≠ 0
    rw [direction,Turn.first,map_inv₀,Complex.conj_ofReal]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Stereo.positive t).ne')) (ht i)
  refine ⟨C,(fun i ↦ C.f (A i) true / C.f (A i) false),_,he,fun i ↦ ?_⟩
  funext b
  cases b
  · exact (mul_one _).symm
  exact (mul_div_cancel₀ _ (he i)).symm

end Laughlin.Occupied.Cut
