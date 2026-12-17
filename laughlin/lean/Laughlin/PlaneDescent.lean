import Laughlin.PlaneReserve

/-! # Stability when reducing the whole droplet to the observation scale -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}


variable {F : Probe m} {k' n' : ℕ}

variable {c : ℝ} (S : Range a b c i)

namespace Steps
variable (T : Steps a b c j F) (hj : i ≤ j)
include T S hj

theorem adjacent (hk : j ≤ k) (A : Fin m → ℂ) :
    |origin F a (k+1) A-origin F a k A| + (zoom c (k+1)).e 2 ≤ (zoom c k).e 2 := by
  have h := T k hk _ (level_mono (Nat.le_succ k)) le_rfl
  have hi := Nat.le_succ_of_le (hj.trans hk)
  have he := h.transfer (S.recenter hi A)
  rw [project (length_mono S.opening.le (Nat.le_succ k)) (S.room hi).le] at he
  exact (add_le_add he le_rfl).trans (S.budget (hj.trans hk))

theorem centers (hk : j ≤ k) (A : Fin m → ℂ) :
    |origin F a k A-origin F a j A| + (zoom c k).e 2 ≤ (zoom c j).e 2 := by
  induction hk with
  | refl => simp
  | @step k hk ih =>
    linarith only [ih,T.adjacent S hj hk A,abs_sub_le (origin F a (k+1) A)
      (origin F a k A) (origin F a j A)]

theorem reduce (hn : level j ≤ n) (hA : Fits (rim b n) o v A) :
    |F n o v A - origin F a j A| ≤ (zoom c j).e 2 := by
  obtain ⟨k,hk,h₁,h₂⟩ := interval hn
  have he := (T k hk n h₁ h₂).transfer hA
  apply (abs_sub_le _ (origin F a k A) _).trans
  rw [add_comm]
  exact (add_le_add le_rfl (he.trans ((zoom c k).weaker (by decide : 2 ≤ 3)))).trans
    (T.centers S hj hk A)

theorem compare {o' v' : ℂ} (hn : level j ≤ n) (hA : Fits (rim b n) o v A)
    (hn' : level j ≤ n') (hJ : Fits (rim b n') o' v' J)
    (h : ∀ l, A l = J l ∨ (length a j ≤ ‖A l‖ ∧ length a j ≤ ‖J l‖)) :
    |F n o v A - F n' o' v' J| ≤ (zoom c j).e 1 := by
  have he : cropped (length a j) A = cropped (length a j) J := by
    funext l
    rcases h l with e|e
    · rw [cropped,cropped,e]
    simp only [cropped,clamp,if_neg (not_lt.mpr e.1),if_neg (not_lt.mpr e.2)]
  have hu := T.reduce S hj hn' hJ
  rw [origin,← he,abs_sub_comm] at hu
  exact (abs_sub_le _ _ _).trans ((add_le_add (T.reduce S hj hn hA) hu).trans ((zoom c j).two 1))

end Steps
end Laughlin.Plane

