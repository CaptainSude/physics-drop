import Laughlin.RowCoefficient

/-! # Summing over increasing pairs with the exterior sign -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}

def triangle (n : ℕ) := (univ : Finset (Fin n × Fin n)).filter (fun e ↦ e.1 < e.2)

theorem upper {G : Type*} [AddCommMonoid G] (f : Fin n → Fin n → G)
    (h : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) = ∑ e ∈ triangle n, (f e.1 e.2 + f e.2 e.1) := by
  have he (i j : Fin n) : f i j =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h'|h'|h'
    · simp [h',h'.not_gt]
    · subst j; simp [h]
    simp [h',h'.not_gt]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [he]
  simp only [sum_add_distrib,triangle,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm (f := fun i j ↦ if j < i then f i j else 0)]

theorem erase_nil (i : Fin n) (x : Space n) : erase i (erase i x) = 0 :=
  (neg_eq_self ℂ _).mp (eq_neg_of_add_eq_zero_left (erase_anti i i x)).symm

theorem wedge_sum (u v : Fin n → ℂ) (x : Space n) :
    lower v (lower u x) = ∑ e ∈ triangle n,
      (u e.1*v e.2-u e.2*v e.1) • erase e.2 (erase e.1 x) := by
  have he : lower v (lower u x) = ∑ i, ∑ j, (u i*v j) • erase j (erase i x) := by
    rw [lower_apply u,map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_smul,lower_apply,smul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [smul_smul]
  rw [he,upper _ (fun i ↦ by rw [erase_nil,smul_zero])]
  apply sum_congr rfl
  intro e _
  rw [eq_neg_of_add_eq_zero_left (erase_anti e.1 e.2 x),smul_neg,sub_smul,sub_eq_add_neg]

end Laughlin.Occupied
