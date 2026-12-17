import Laughlin.PlaneSegment

/-! # The cost of moving remote poles -/
noncomputable section
namespace Laughlin.Plane
open MeasureTheory Real Finset Filter
open scoped Topology

variable {A B C e b u a g h r s d t x y : ℝ} {i j k l m n N : ℕ} {P : Precision}

open scoped ComplexConjugate
variable {z w v u₀ u₁ : ℂ} {μ : Measure ℂ} {X : List ℂ}

variable {A J K : Fin m → ℂ} {o : ℂ}

abbrev Probe (m : ℕ) := ℕ → ℂ → ℂ → (Fin m → ℂ) → ℝ
variable {F : Probe m} {k' n' : ℕ}

/-- The derivative in a straight motion of a list is the sum of its
logarithmic derivatives, including the normalization term. A stationary
label has zero coefficient. -/
structure Direction (P : Precision) (F : Probe m) (n : ℕ) (o v : ℂ)
    (A J : Fin m → ℂ) (t r : ℝ) where
  μ : Measure ℂ
  T : Ward.Cloud P μ
  speed : Fin m → ℂ
  count : (m:ℝ) ≤ P.B
  cost : ∀ i, ‖speed i‖ ≤ P.B
  fixed : ∀ i, A i = J i → speed i = 0
  change : HasDerivAt (fun s ↦ F n o v (segment A J s))
    (∑ i, (speed i * T.response (marks o v (segment A J t) i)).re) t
  localData : ∀ i, r/2 ≤ ‖segment A J t i‖ →
    Nonempty (Ward.Cloud.Disc T (marks o v (segment A J t) i))

namespace Direction
variable (L : Direction P F n o v A J t r)
include L

theorem bound (H : Safe r A J) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |∑ i, (L.speed i * L.T.response (marks o v (segment A J t) i)).re| ≤ P.e 5 := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (le_of_eq (P.pay 5))
  apply le_trans _ (mul_le_mul_of_nonneg_right L.count (P.positive _).le)
  apply le_trans _ (le_of_eq (show (∑ _i : Fin m, P.e 6) = (m:ℝ)*P.e (5+1) by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
  apply sum_le_sum
  intro i _
  rcases H.clear t ht i with he|he
  · rw [L.fixed _ he,zero_mul,Complex.zero_re,abs_zero]; exact (P.positive _).le
  exact (L.localData i he).some.directional (L.cost i) rfl

end Direction

theorem traverse (H : Safe r A J)
    (L : ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (Direction P F n o v A J t r)) :
    |F n o v A - F n o v J| ≤ P.e 5 := by
  let f x := F n o v (segment A J x)
  have hf (x) (hx : x ∈ Set.Icc (0:ℝ) 1) : DifferentiableAt ℝ f x :=
    (L x hx).some.change.differentiableAt
  have he (x) (hx : x ∈ Set.Icc (0:ℝ) 1) : ‖deriv f x‖ ≤ P.e 5 := by
    rw [Real.norm_eq_abs]
    exact (congrArg abs (L x hx).some.change.deriv).trans_le ((L x hx).some.bound H hx)
  have hi := Convex.norm_image_sub_le_of_norm_deriv_le hf he (convex_Icc (0:ℝ) 1)
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  simpa [f,show segment A J 0 = A from funext (fun _ ↦ start ..),
    show segment A J 1 = J from funext (fun _ ↦ finish ..),Real.norm_eq_abs] using hi

end Laughlin.Plane

