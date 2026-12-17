import Laughlin.TensorSlot

/-! # The terms with equal and with unequal excitation slots -/
noncomputable section
namespace Laughlin.Transport.Orbital
open MeasureTheory Sphere Finset Real
open scoped ComplexConjugate Topology
variable {k q : ℕ} {z w : ℂ}
  {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ] {μ : Measure X}
  {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν} {B : Axes μ d R} {a x y : X}

theorem mate_inner (x y : Pair) : inner (mate x) (mate y) = conj (inner x y) := by
  simp only [mate,inner,Bool.false_eq_true,↓reduceIte,map_add,map_mul,map_neg,
    starRingEnd_self_apply]
  ring

theorem diagonal (x y : Pair) (i : Fin q) :
    read (word (slot x i)) (word (slot y i)) =
      conj (inner x y) * inner x y ^ (q-1) := by
  rw [product,← mul_prod_erase _ _ (mem_univ i)]
  have h (j) (hj : j ∈ univ.erase i) : inner (slot x i j) (slot y i j) = inner x y := by
    simp only [slot,if_neg (mem_erase.mp hj).1]
  rw [prod_congr rfl h,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp [slot,mate_inner]

theorem off (x y : Pair) {i j : Fin q} (hne : j ≠ i) :
    read (word (slot x i)) (word (slot y j)) =
      inner (mate x) y * (inner x (mate y) * inner x y ^ (q-2)) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne,mem_univ _⟩
  rw [product,← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ hj]
  have h (l) (hl : l ∈ (univ.erase i).erase j) :
      inner (slot x i l) (slot y j l) = inner x y := by
    obtain ⟨hl₁,hl₂⟩ := mem_erase.mp hl
    simp only [slot,if_neg hl₁,if_neg (mem_erase.mp hl₂).1]
  rw [prod_congr rfl h,prod_const,card_erase_of_mem hj,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin]
  simp only [slot,↓reduceIte,if_neg hne,if_neg hne.symm,Nat.sub_sub]

theorem inner_sum (x y : Pair) (i : Fin q) :
    (∑ j : Fin q, read (word (slot x i)) (word (slot y j))) =
      conj (inner x y) * inner x y^(q-1) +
        ↑(q-1:ℕ) * (inner (mate x) y * (inner x (mate y) * inner x y^(q-2))) := by
  rw [← add_sum_erase _ _ (mem_univ i),diagonal,
    sum_congr rfl (fun _ hj ↦ off x y (mem_erase.mp hj).1),sum_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul]

end Laughlin.Transport.Orbital
