import Laughlin.CenteredPanel

/-! # In a centered unitary frame each electron contributes a linear factor -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Tracer Sphere Finset Polynomial

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {m N : ℕ} {ℓ : ℝ} {o : X}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {A : Config X m} {i : Fin m} {Ω : Config X m → V}
variable {D : Panel d A i ℓ}

namespace Centered
variable (F : Centered B o N D)

def linear (x : X) : ℂ[X] :=
  C (F.t x * F.t (A i)) * (C (B.v (A i) x) - C (h d (A i) x * (ℓ:ℂ)) * Polynomial.X)

theorem degree (x) : (F.linear x).natDegree ≤ 1 := by
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_sub_le ..).trans
  apply max_le (by simp)
  exact (natDegree_C_mul_le ..).trans natDegree_X.le

theorem factor (x z) :
    F.t (A i) / F.t (D.point z i) * wedge d B.v o x (D.point z i) =
      (centered ℓ z : ℂ) * (F.linear x).eval z := by
  have hn : F.t (D.point z i) ≠ 0 := norm_ne_zero_iff.mp (by rw [F.unit]; norm_num)
  have he : h d (A i) (D.point z i) = (centered ℓ z:ℂ) := by
    rw [Sphere.h,D.chord,if_pos rfl,height_centered]
  rw [F.trans,wedge,F.angle,he,linear,eval_mul,eval_C,eval_sub,eval_mul,eval_C,eval_X,eval_C]
  field_simp

def block (x : Config X N) :=
  C (vacuum B o x * ∏ j ∈ univ.erase i, insertions B o (A j) x) * ∏ k, F.linear (x k)

theorem block_degree (x) : (F.block x).natDegree ≤ N := by
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using
    sum_le_sum (s := univ) (fun k _ ↦ F.degree (x k))

theorem evaluate (x : Config X N) (z) :
    D.phase z * amplitude B o (D.point z) x =
      (metric N ℓ ‖z‖ : ℂ) * (F.block x).eval z := by
  have he :
      D.phase z * insertions B o (D.point z i) x =
        (metric N ℓ ‖z‖ : ℂ) * ∏ k, (F.linear (x k)).eval z := by
    have ht := prod_congr (s₁ := univ) rfl (fun k _ ↦ F.factor (x k) z)
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin] at ht
    rw [F.phase,metric,Complex.ofReal_pow]
    exact ht
  rw [amplitude,← prod_erase_mul _ (fun j ↦ insertions B o (D.point z j) x) (mem_univ i)]
  have hx : (∏ j ∈ univ.erase i, insertions B o (D.point z j) x) =
      ∏ j ∈ univ.erase i, insertions B o (A j) x :=
    prod_congr rfl fun j hj ↦ by rw [F.fixed z j (mem_erase.mp hj).1]
  rw [hx,block,eval_mul,eval_C,eval_prod]
  linear_combination (vacuum B o x * ∏ j ∈ univ.erase i, insertions B o (A j) x) * he

end Centered
end Laughlin.Motion
