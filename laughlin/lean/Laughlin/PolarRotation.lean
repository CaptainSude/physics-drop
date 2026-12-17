import Laughlin.PolarGenerator

/-! # The pair interaction preserves particle number and angular momentum -/
noncomputable section
namespace Laughlin.Occupied.Polar
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Chart Transport
variable {x y : Space n} {w : Space (q+1)} {r L : ℕ}
variable (a : ℝ)

theorem row_weight (b : ℕ) (x : Space (q+1)) :
    weight _ a (row q b x) = row q b (weight _ a x) + (b:ℝ) • row q b x := by
  simp only [row_apply,map_sum,smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := (mem_slots.mp hi).1
  rw [(weight _ _).map_smul_of_tower,cut_weight,cut_weight,map_add,
    (cut _ _).map_smul_of_tower,add_assoc,← add_smul,← Nat.cast_add,
    Nat.add_sub_of_le (show i ≤ b by omega),smul_add,smul_comm _ (b:ℝ)]

def interaction (q : ℕ) := (Source.operator q).restrictScalars ℝ

theorem row_invariant {P : End (q+1)} (h : Herm (P.restrictScalars ℝ)) (f : ℕ → ℝ)
    (hr : ∀ b x, P (row q b x) = row q b (P x) + f b • row q b x) (x : Space (q+1)) :
    Source.operator q (P x) = P (Source.operator q x) := by
  apply ext_inner_left ℝ
  intro y
  have hp (u v) : inner ℝ u (P v) = inner ℝ (P u) v := h u v
  rw [hp,Source.formula,Source.formula]
  refine sum_congr rfl fun b _ ↦ ?_
  have ht := hp (row q b y) (row q b x)
  rw [hr,hr,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right] at ht
  exact add_right_cancel ht

theorem angular_commutes (q : ℕ) :
    interaction q * generator _ a = generator _ a * interaction q := by
  apply ContinuousLinearMap.ext
  exact row_invariant (P := weight _ a) (self _) Nat.cast (row_weight _)

theorem count_commutes (x : Space (q+1)) :
    Source.operator q (Q _ x) = Q _ (Source.operator q x) := by
  refine row_invariant (P := Q _) (fun u v ↦ (Cut.symmetric u v).symm) (fun _ ↦ -2) ?_ x
  intro b w
  rw [Cut.shifted,neg_smul,two_smul,← sub_eq_add_neg,sub_add_eq_sub_sub]

end Laughlin.Occupied.Polar
