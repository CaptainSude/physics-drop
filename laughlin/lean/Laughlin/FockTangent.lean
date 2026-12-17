import Laughlin.FockContinuous

/-! # The first variation is a ground orbital plus one excitation -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
open Chart
variable {C : Affine μ d} {u v : Pair}
variable {s p t : ℂ}

theorem decompose (B : Axes μ d R) (a x : X) (v : Pair) :
    ∃ s t : ℂ, v = s • ray B a x + t • mate (ray B a x) := by
  have he : conj (ray B a x false) * ray B a x false +
      conj (ray B a x true) * ray B a x true = 1 := by
    simp only [mul_comm (conj _) _,Complex.mul_conj,← Complex.sq_norm,
      ← Complex.ofReal_add]
    exact_mod_cast B.unitSpin a x
  refine ⟨inner (ray B a x) v, inner (mate (ray B a x)) v,?_⟩
  funext b
  cases b <;> simp only [inner,mate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Bool.false_eq_true,↓reduceIte,map_neg,starRingEnd_self_apply]
  · linear_combination -(v false)*he
  linear_combination -(v true)*he

theorem tangent_sum (q : ℕ) (u v : Pair) (σ : Fin q → Bool) :
    coefficient q u v 1 σ =
      ∑ i : Fin q, v (σ i) * ∏ j ∈ univ.erase i, u (σ j) := by
  rw [coefficient,powersetCard_one,sum_map]
  simp [Finset.sdiff_singleton_eq_erase]

theorem tangent_decomp (q : ℕ) (u : Pair) (s p t : ℂ) :
    coefficient q (s • u) (p • u + t • mate u) 1 =
      s^(q-1) • ((p*q) • ground q u + coefficient q u (t • mate u) 1) := by
  funext σ
  rw [tangent_sum,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,tangent_sum,
    smul_eq_mul,smul_eq_mul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,prod_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have he (i : Fin q) :
      (p*u (σ i)+t*mate u (σ i)) * (s^(q-1) * ∏ j ∈ univ.erase i, u (σ j)) =
      s^(q-1) * (p*ground q u σ + t*mate u (σ i)*(∏ j ∈ univ.erase i, u (σ j))) := by
    rw [ground,word,← mul_prod_erase _ _ (mem_univ i)]
    ring
  simp_rw [he]
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Laughlin.Transport.Orbital
