import Laughlin.PluralPole

/-! # Homogeneity of the many-electron section in each spinor -/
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

def exteriorWave (A : Fin m → Pair) (r : Fin n → Pair) : ℂ :=
  (∏ i, ∏ j, if i < j then cross (r i) (r j) ^ 3 else 1) * ∏ i, factors A (r i)

theorem degrees (z : Config n) :
    (∏ i, ∏ j, if i < j then z i*z j else 1) = ∏ i, z i ^ (n-1) := by
  let f (i j : Fin n) := if i < j then z i else 1
  let g (i j : Fin n) := if i < j then z j else 1
  have h (i j) : (if i < j then z i*z j else 1) = f i j * g i j := by
    unfold f g
    split <;> simp
  simp_rw [h,prod_mul_distrib]
  rw [prod_comm (f := g),← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_mul_distrib,← mul_prod_erase _ _ (mem_univ i)]
  have he (j : Fin n) (hj : j ∈ univ.erase i) : f i j * g j i = z i := by
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with hl|hl <;> simp [f,g,hl,not_lt_of_ge hl.le]
  rw [prod_congr rfl he,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  simp [f,g]

theorem affine_wave (p : Config m) (x : Config n) :
    exteriorWave (sites p) (sites x) = wave p x := by
  rw [exteriorWave,wave]
  have he (i j) : cross (sites x i) (sites x j) = x j - x i := by
    simp [cross,sites,site,Turn.pair]
  simp_rw [he]
  exact congrArg (_ * ·) (prod_congr rfl fun i _ ↦ affine_product p (x i))

end Laughlin.Occupied.Cut
