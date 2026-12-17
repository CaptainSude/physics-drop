import Laughlin.CutDual

/-! # Characterizing the discarded space by any full set of annihilators -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
variable {P : Columns (q+1)} {U : Fin m → Fin (q+1) → ℂ}

theorem duplicate (hu : ∀ i, Excluded A (U i)) (x) : Excluded A (combine U x) := by
  intro v hv
  change dot v (∑ i, x i • U i) = _
  rw [dot_right]
  exact sum_eq_zero fun i _ ↦ by rw [hu i v hv,mul_zero]

theorem fill (hm : m ≤ q) (ha : Adapted A P) (hu : ∀ i, Excluded A (U i))
    (hi : Function.Injective (combine U)) (hv : Excluded A v) : ∃ x, combine U x = v := by
  let L := (readTail P m).comp (combine U)
  have hf : Function.Injective L := by
    intro x y h
    exact hi (equal_complement ha (duplicate hu x) (duplicate hu y)
      (fun i h' ↦ congrFun h ⟨i,h'⟩))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dimension hm)).mp hf
  obtain ⟨x,hx⟩ := hs (readTail P m v)
  exact ⟨x,equal_complement ha (duplicate hu x) hv (fun i h' ↦ congrFun hx ⟨i,h'⟩)⟩

theorem point_excluded (A : Fin m → Pair) (q : ℕ) (i) : Excluded A (points A q i) :=
  fun _ hu ↦ at_label hu _

theorem lower_combine (x) (w : Space (q+1)) :
    lower (combine U x) w = ∑ i, x i • lower (U i) w := by
  simp only [combine,LinearMap.coe_mk,AddHom.coe_mk,lower_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,sum_smul,smul_sum,smul_smul]
  rw [sum_comm]

theorem intersection (hm : m ≤ q) (ha : Adapted A P)
    (hi : Function.Injective (combine (points A q))) (w : Space (q+1)) :
    w ∈ retained A q ↔ ∀ i, lower (points A q i) w = 0 := by
  refine ⟨fun hw i ↦ hw _ (point_excluded A q i),fun hw v hv ↦ ?_⟩
  obtain ⟨x,rfl⟩ := fill hm ha (point_excluded A q) hi hv
  rw [lower_combine]
  simp [hw]

end Laughlin.Occupied.Cut
