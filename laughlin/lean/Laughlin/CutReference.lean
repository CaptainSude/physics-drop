import Laughlin.CutOrdinary
import Laughlin.StillSupply

/-! # Identifying the reference compression inside the full spherical apparatus -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital Sphere MeasureTheory
variable {X : Type} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {ν : Measure Θ} {d : X → X → ℝ} {R : Angle ν}
  {x y : X}
variable (B : Axes μ d R) (o : X)
open Chart Transport
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {N : ℕ} {K : ℝ} {A : Fin m → X} {α β ι : Type} [Fintype α] [Zero α] [Fintype β] [Zero β]

theorem from_apparatus (hq : 2 ≤ q) (hm : 2*m ≤ q) (hd : Different d A)
    (c : X) (F : Apparatus (Space (q+1)) α β ι μ d A N K)
    (he : ∀ w, F.M.H w = H q w)
    (hc : ∀ i w, F.M.C i w = lower (points (rays B c A) q i) w) :
    Nonempty (Reference μ d N K A (compression B o q (by omega) A)) := by
  have hm' : m ≤ q := by omega
  let P := basis B c q hm' A
  have ha : Adapted (rays B c A) P := basis_ok B c _ _
  obtain ⟨U,hU⟩ := choose_chart B o hq hm' A c P ha
  let L := (inclusion (kept q m) P).comp U.toLinearIsometry
  have hi (w) : (∃ x, L x = w) ↔ ∀ i, F.M.C i w = 0 := by
    simp_rw [hc]
    rw [← intersection hm' ha (independent B c (by omega) hm hd),← image ha]
    exact ⟨fun ⟨x,hx⟩ ↦ ⟨U x,hx⟩,fun ⟨x,hx⟩ ↦ ⟨U.symm x,by
      change J _ _ (U (U.symm x)) = _
      rw [U.apply_symm_apply,hx]⟩⟩
  exact ⟨{ H := Space (q+1)
           α := α
           β := β
           I := ι
           P := F
           J := L
           restrict := fun w ↦ (he _).trans (hU w).symm
           vanish := fun i x ↦ (hi _).mp ⟨x,rfl⟩ i
           full := fun w ↦ (hi w).mpr }⟩

end Laughlin.Occupied.Cut
