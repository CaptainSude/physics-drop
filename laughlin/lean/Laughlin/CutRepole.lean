import Laughlin.CutChange

/-! # The chart transition acts isometrically on every compressed Fock sector -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
variable (C : Turn) {A' : Fin m → Pair} {P P' : Columns (q+1)}

theorem retained_move (h : Moves C A A') (w : Space (q+1)) (hw : w ∈ retained A q) :
    (C.power q).real w ∈ retained A' q := by
  intro v hv
  let U := C.power q
  let v₀ := fun i ↦ dot (U.U i) v
  have he : U.act v₀ = v := U.reconstruct v
  have hf : Excluded A v₀ := by
    intro u hu
    rw [← metric U,he]
    exact hv _ (moved C h hu)
  change lower v (U.Y w) = 0
  rw [← he,← U.Y_lower,hw _ hf,map_zero]

theorem preserves (hq : 2 ≤ q) (w : Space (q+1)) :
    H q ((C.power q).real w) = H q w := by
  obtain ⟨k,rfl⟩ : ∃ k, q = k+2 := ⟨q-2,(Nat.sub_add_cancel hq).symm⟩
  exact C.H_invariant w

theorem change (hq : 2 ≤ q) (h : Moves C A A') (ha : Adapted A P) (ha' : Adapted A' P') :
    ∃ U : Switch (q-m+1), ∀ x,
      H q (J (kept q m) P x) = H q (J (kept q m) P' (U x)) := by
  let F := (C.power q).real.toLinearIsometry.comp (inclusion (kept q m) P)
  obtain ⟨U,hu⟩ := switch F (inclusion (kept q m) P') (fun x ↦
    (image ha' _).mpr (retained_move C h _ ((image ha _).mp ⟨x,rfl⟩)))
  refine ⟨U,fun x ↦ ?_⟩
  rw [← include_apply,← include_apply,hu]
  exact (preserves C hq _).symm

end Laughlin.Occupied.Cut
