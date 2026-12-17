import Laughlin.SymmetricMetric

/-! # Polynomial components of a pure tensor and their first variations -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

def mono (r : Pair) (p : Fin (q+1)) := r true ^ p.val * r false ^ (q-p.val)

def tangent (r s : Pair) (p : Fin (q+1)) :=
  (p.val:ℂ) * r true ^ (p.val-1) * s true * r false ^ (q-p.val) +
    r true ^ p.val * (↑(q-p.val:ℕ) * r false ^ (q-p.val-1) * s false)

theorem pure (r : Pair) (σ : Spin.Bits q) : ground q r σ = mono r (label σ) := by
  have he : ∏ i ∈ ones σ, r (σ i) = ∏ _i ∈ ones σ, r true :=
    prod_congr rfl fun i hi ↦ by rw [(mem_ones ..).mp hi]
  have hf : ∏ i ∈ univ \ ones σ, r (σ i) = ∏ _i ∈ univ \ ones σ, r false := by
    refine prod_congr rfl fun i hi ↦ ?_
    have hn : σ i ≠ true := fun h ↦ (mem_sdiff.mp hi).2 ((mem_ones ..).mpr h)
    rw [Bool.eq_false_iff.mpr hn]
  rw [ground,word,← prod_sdiff (subset_univ (ones σ)),he,hf,prod_const,prod_const,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,mul_comm]
  rfl

theorem vary (r s : Pair) (i : Bool) : HasDerivAt (fun z ↦ change r s z i) (s i) 0 := by
  simpa only [one_mul] using ((hasDerivAt_id' (0:ℂ)).mul_const (s i)).add_const (r i)

theorem variation (r s : Pair) (σ : Spin.Bits q) :
    HasDerivAt (fun z ↦ ground q (change r s z) σ) (coefficient q r s 1 σ) 0 := by
  refine (HasDerivAt.fun_finset_prod (u := univ) (f := fun i z ↦ change r s z (σ i))
    (f' := fun i ↦ s (σ i)) (fun i _ ↦ vary r s (σ i))).congr_deriv ?_
  rw [tangent_sum]
  exact sum_congr rfl fun j _ ↦ by
    simp only [change,zero_mul,zero_add,smul_eq_mul]
    rw [mul_comm]

theorem component (r s : Pair) (σ : Spin.Bits q) :
    coefficient q r s 1 σ = tangent r s (label σ) := by
  have he := variation r s σ
  simp_rw [pure,mono] at he
  have hd := ((vary r s true).fun_pow (label σ).val).fun_mul
    ((vary r s false).fun_pow (q-(label σ).val))
  simp only [change,zero_mul,zero_add] at hd
  exact he.unique hd

end Laughlin.Occupied
