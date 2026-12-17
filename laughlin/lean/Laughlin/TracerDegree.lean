import Laughlin.MobileSupply

/-! # The degree bound in each moving tracer -/
noncomputable section
namespace Laughlin.Occupied.Mobile
open Chart Finset Function Polynomial
variable {n m : ℕ} {p : Config m} {x y : Config n}
  {U : Config m → Config n → ℂ}

def degree (n : ℕ) (f : Config m → ℂ) :=
  ∀ p i, ∃ P : Polynomial ℂ, P.natDegree ≤ n ∧ ∀ z, f (update p i z) = P.eval z

def Lowest (U : Config m → Config n → ℂ) :=
  ∀ x, degree n (fun p ↦ U p x)

theorem holes_change (p : Config m) (i : Fin m) (t z : ℂ) :
    (holes (update p i z)).eval t =
      (t-z) * ∏ j ∈ univ.erase i, (t - p j) := by
  simp only [holes,eval_prod,eval_sub,eval_X,eval_C]
  rw [← mul_prod_erase _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [update_of_ne (mem_erase.mp hj).1]

theorem holes_degree (x : Config n) : (holes x).natDegree = n := by
  rw [holes,natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
  simp

theorem tracer_slice (p : Config m) (x : Config n) (i : Fin m) :
    ∃ a : ℂ, ∀ t, wave (update p i t) x = a * (holes x).eval t := by
  let u := ∏ i, ∏ j, if i < j then (x j-x i)^3 else 1
  let b (l : Fin n) := ∏ j ∈ univ.erase i, (x l - p j)
  refine ⟨u * ∏ l, -b l,fun t ↦ ?_⟩
  rw [wave,mul_assoc]
  apply congrArg (u * ·)
  conv_rhs => rw [holes,eval_prod,← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [holes_change,eval_sub,eval_X,eval_C]
  unfold b
  ring

theorem wave_lowest : Lowest (wave (n := n) (m := m)) := by
  intro x p i
  obtain ⟨a,h⟩ := tracer_slice p x i
  refine ⟨C a * holes x,(natDegree_C_mul_le ..).trans (holes_degree x).le,?_⟩
  exact fun t ↦ by simp only [h,eval_mul,eval_C]

end Laughlin.Occupied.Mobile
