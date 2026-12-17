import Laughlin.PluralField
import Laughlin.PluralDeterminant

/-! # Extending identities across the coordinate hyperplanes -/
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

theorem sample_continuous (q n : ℕ) : Continuous (sampleAt (n := n) q) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun y : Fin (n+1) → Pair ↦ sampleAt q (Fin.tail y)) :=
      ih.comp (continuous_pi fun i ↦ continuous_apply i.succ)
    have ht : Continuous (fun y : Fin (n+1) → Pair ↦ lower (curve q (y 0))) := by
      unfold lower
      simp_rw [curve_value,mono]
      fun_prop
    exact h.clm_comp ht

theorem wave_continuous (A : Fin m → Pair) :
    Continuous (exteriorWave A (n := n)) := by
  unfold exteriorWave cross factors
  apply Continuous.mul
  · refine continuous_finset_prod _ fun i _ ↦ continuous_finset_prod _ fun j _ ↦ ?_
    split_ifs <;> fun_prop
  unfold cross
  fun_prop

theorem extend_points {f g : (Fin n → Pair) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ y, (∀ i, y i false ≠ 0) → f y = g y) (y : Fin n → Pair) :
    f y = g y := by
  suffices ∀ S : Finset (Fin n), ∀ r, (∀ i, i ∉ S → r i false ≠ 0) → f r = g r from
    this univ y (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun r h ↦ he r (by simpa using h)
  | @insert i S hi ih =>
    intro r hr
    let w : Pair → Fin n → Pair := Function.update r i
    have hw : Continuous w := by
      refine continuous_pi fun j ↦ ?_
      by_cases h : j = i
      · subst j; simpa [w] using (continuous_id : Continuous (fun u : Pair ↦ u))
      simp only [w,Function.update_of_ne h,continuous_const]
    suffices f (w (r i)) = g (w (r i)) by simpa [w] using this
    apply across (hf.comp hw) (hg.comp hw)
    intro s hs
    apply ih
    intro j hj
    by_cases h : j = i
    · subst j; simpa [w] using hs
    rw [show w s j = _ from Function.update_of_ne h s r]
    exact hr j (by simp [h,hj])

end Laughlin.Occupied.Cut
