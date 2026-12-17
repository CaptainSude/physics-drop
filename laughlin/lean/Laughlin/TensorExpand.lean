import Laughlin.TensorApparatus
import Laughlin.TensorFields

/-! # The binomial expansion of a rotated pure tensor -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}
variable {u v : Pair} {p : ℂ} {j : ℕ}

def coefficient (q : ℕ) (u v : Pair) (j : ℕ) : Block q := fun σ ↦
  ∑ S ∈ powersetCard j (univ : Finset (Fin q)),
    (∏ i ∈ S, v (σ i)) * ∏ i ∈ univ \ S, u (σ i)

def change (u v : Pair) (z : ℂ) : Pair := fun b ↦ z*v b + u b

theorem expansion (q : ℕ) (u v : Pair) (z : ℂ) :
    ground q (change u v z) = ∑ j ∈ range (q+1), z^j • coefficient q u v j := by
  funext σ
  simp only [ground,word,change,sum_apply,Pi.smul_apply,smul_eq_mul,coefficient]
  rw [prod_add (fun i ↦ z*v (σ i)) (fun i ↦ u (σ i)),sum_powerset,card_univ,
    Fintype.card_fin]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hS).2,mul_assoc]

theorem base (q : ℕ) (u v : Pair) : coefficient q u v 0 = ground q u := by
  funext σ
  simp [coefficient,ground,word]

theorem singleton (q : ℕ) (u : Pair) (p : ℂ) :
    coefficient q u (p • mate u) 1 = p • ∑ i : Fin q, word (slot u i) := by
  funext σ
  rw [coefficient,powersetCard_one,sum_map,Pi.smul_apply,sum_apply,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  change (∏ j ∈ ({i} : Finset (Fin q)), (p • mate u) (σ j)) *
    (∏ j ∈ univ \ {i}, u (σ j)) = _
  rw [prod_singleton,Pi.smul_apply,smul_eq_mul,Finset.sdiff_singleton_eq_erase,word,
    ← mul_prod_erase _ _ (mem_univ i),mul_assoc]
  simp only [slot,↓reduceIte]
  congr 2
  exact prod_congr rfl fun j hj ↦ by rw [if_neg (mem_erase.mp hj).1]

theorem rescale (q : ℕ) (u : Pair) (p : ℂ) :
    ground q (p • u) = p^q • ground q u := by
  funext σ
  simp [ground,word,prod_mul_distrib]

end Laughlin.Transport.Orbital
