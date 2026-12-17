import Laughlin.JointColumns

/-! # The scalar metric factor in the affine gauge -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}
variable {C : Affine μ d}
def AtPole (B : Axes μ d R) (C : Affine μ d) (a : X) :=
  ∀ z, represents B a (C.point z) (first z) (z*(first z:ℂ))

def gauge (d : X → X → ℝ) (a : X) (q : ℕ) (x : Fin n → X) :=
  ∏ i, h d a (x i)^q

namespace AtPole
variable (O : AtPole B C a)
include O

theorem ratio (z) : B.v a (C.point z) = z*h d a (C.point z) := by
  obtain ⟨g,hg,he,hh⟩ := O z
  apply mul_left_cancel₀ (norm_pos_iff.mp (by rw [hg]; norm_num))
  rw [← hh,mul_left_comm g,← he]

theorem first_sq (z) : ‖h d a (C.point z)‖^2 = (metric z)⁻¹ := by
  obtain ⟨g,hg,he,_⟩ := O z
  have ht := congrArg norm he
  rw [norm_mul,hg,one_mul,first,Complex.ofReal_inv,norm_inv,Complex.norm_of_nonneg
    (liftRadius_pos _).le] at ht
  rw [← ht,inv_pow,liftRadius_sq]

theorem row (z) (hi : i ≤ q) :
    field B a q i (C.point z) = z^i*h d a (C.point z)^q := by
  rw [field,O.ratio,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le hi]

theorem tensor (z : Config n) (he : ∀ i, e i ≤ q) :
    basis B a q e (C.point ∘ z) = power e z * gauge d a q (C.point ∘ z) := by
  simp only [basis,Function.comp_apply,O.row _ (he _),prod_mul_distrib,power,gauge]

theorem magnitude (z : Config n) (q) :
    ‖gauge d a q (C.point ∘ z)‖^2 = (metricProd z q)⁻¹ := by
  rw [gauge,norm_prod,← prod_pow,metricProd,← prod_inv_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply,norm_pow,← pow_mul,Nat.mul_comm,pow_mul,O.first_sq,inv_pow]

theorem separated (z : Config n) (q) (hq : flux n 2 ≤ q) (u : ℂ) :
    assembled (basis B a q) u (C.point ∘ z) = splitWave u z * gauge d a q (C.point ∘ z) := by
  rw [assembled,split_sum,sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc,(column n k).value,sum_mul]
  congr 1
  refine sum_congr rfl fun e he ↦ ?_
  rw [O.tensor z (fun i ↦ ((column n k).cap e he i).trans hq),mul_assoc]

theorem origin (z : Config n) (q) (hq : flux n 2 ≤ q) :
    reference (basis B a q) (C.point ∘ z) =
      polarWave 2 z * gauge d a q (C.point ∘ z) := by
  rw [reference,(table 2 n).value,sum_mul]
  refine sum_congr rfl fun e he ↦ ?_
  rw [O.tensor z (fun i ↦ ((table 2 n).cap e he i).trans hq),mul_assoc]

end AtPole
end Laughlin.Split
