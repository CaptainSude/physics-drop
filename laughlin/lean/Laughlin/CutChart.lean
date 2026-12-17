import Laughlin.CutForms

/-! # Passing to the missing pole and evaluating a scaled polynomial -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Polynomial Filter Axis
open scoped Topology

theorem across {f g : Pair → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ r : Pair, r false ≠ 0 → f r = g r) (r : Pair) : f r = g r := by
  by_cases h : r false = 0
  · let p := fun z ↦ Turn.pair z (r true)
    have hp : Continuous p := by
      refine continuous_pi fun b ↦ ?_
      cases b <;> simp [p,Turn.pair,continuous_const,continuous_id']
    have hz : r = p 0 := by
      funext b
      cases b <;> simp [h,p,Turn.pair]
    rw [hz]
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hf.comp hp).continuousAt.continuousWithinAt (s := {0}ᶜ) |>.tendsto)
      ((hg.comp hp).continuousAt.continuousWithinAt (s := {0}ᶜ) |>.tendsto)
      (by filter_upwards [self_mem_nhdsWithin] with z hz; exact he _ hz)
  exact he _ h

def vector (q : ℕ) (S : ℝ) (p : ℂ[X]) := dual q (orbital q S p)

def coord (S : ℝ) (r : Pair) := (√S:ℂ) * r true / r false

theorem scaled {p : ℂ[X]} (hp : p.natDegree ≤ q) (S : ℝ) (hr : r false ≠ 0) :
    form (vector q S p) r = r false ^ q * p.eval (coord S r) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp),← Fin.sum_univ_eq_sum_range,mul_sum,form,dot]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [vector,dual,starRingEnd_self_apply,curve_value,scale,← mul_assoc,
    mul_comm (orbital ..),orbital_eq hp,mono,coord,div_pow,mul_pow]
  conv_rhs => arg 1; rw [← Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt),pow_add]
  field_simp

end Laughlin.Occupied.Cut
