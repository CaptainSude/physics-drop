import Laughlin.RowTransform
import Laughlin.BareSpectrum

/-! # Identifying the sphere integral with the unpinned occupation Hamiltonian -/
noncomputable section
namespace Laughlin.Occupied
open Finset
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n}
open Transport.Orbital Real
variable {σ τ : Spin.Bits q} {p : Fin (q+1)} {r s : Pair}
  {z w : Block q} {a b : Fin (q+1) → ℂ}
open MeasureTheory Sphere
variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν} {B : Axes μ d R}
  {o x y : X}
variable (B : Axes μ d R) (o : X) (k : ℕ)

theorem index_range (b : Fin (2*(k+2)-2+1)) : b.val+1 ∈ Ico 1 (2*(k+2)) := by
  rw [mem_Ico]
  omega

theorem row_sum (w : Space (k+2+1)) :
    (∑ i : Fin (2*(k+2)-2+1), ‖row (k+2) (i.val+1) w‖^2) = H _ w := by
  refine sum_bij (fun i _ ↦ i.val+1) (fun i _ ↦ index_range k i) ?_ ?_ (fun _ _ ↦ rfl)
  · exact fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h)
  intro b hb
  rw [mem_Ico] at hb
  exact ⟨⟨b-1,by omega⟩,mem_univ _,by dsimp; omega⟩

variable [IsProbabilityMeasure μ]
theorem pair_integrable : Integrable (system B o k).pair μ := by
  let T := system B o k
  let U := Transport.Diagonal.flow T.selfadjoint (F := T.null) (H := T.energy) (fun _ ↦ Iff.rfl)
    (fun _ ↦ rfl) T.J J_sq iso T.imaginary
  exact T.pair_int U rfl

variable [IsProbabilityMeasure ν]

theorem energy (w : Space (k+2+1)) : (system B o k).energy w = H _ w := by
  let φ := (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ _ w)
  have he (x : X) : φ ((system B o k).pair x) =
      ‖∑ b, ψ B o (2*(k+2)-2) b x • row (k+2) (b.val+1) w‖^2 := by
    rw [← pair_coordinates,← down_apply,← lower_value]
    exact (system B o k).pair_form _ _
  have h := φ.integral_comp_comm (pair_integrable B o k)
  simp_rw [he] at h
  rw [parseval,row_sum] at h
  rw [Fields.energy,Fields.interaction,ContinuousLinearMap.smul_apply,real_inner_smul_right]
  have hm : Transport.multiplicity k = (↑(2*(k+2)-2:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub (by omega)]
    unfold Transport.multiplicity
    push_cast
    ring
  rw [hm]
  change _ * φ _ = _
  rw [← h,mul_inv_cancel_left₀ (by positivity)]

end Laughlin.Occupied
