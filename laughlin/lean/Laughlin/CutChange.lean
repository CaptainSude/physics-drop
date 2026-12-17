import Laughlin.CutSpace

/-! # Transport of the intrinsic multiplicity condition under a change of pole -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
variable (C : Turn) {A' : Fin m → Pair}

theorem metric (P : Columns (q+1)) (u v) :
    dot (P.act u) (P.act v) = dot u v := by
  change dot (∑ i, u i • P.U i) (∑ i, v i • P.U i) = _
  rw [dot_left]
  simp_rw [dot_right,P.axes]
  simp [dot]

theorem transport_form (u : Fin (q+1) → ℂ) (r) :
    form ((C.power q).act u) (C.f r) = form u r := by
  rw [form,form,← C.realizes,metric]

def Moves (A A' : Fin m → Pair) :=
  ∀ i, ∃ z : ℂ, C.f (A i) = z • A' i

theorem move_product (h : Moves C A A') :
    ∃ z : ℂ, ∀ r, factors A r = z * factors A' (C.f r) := by
  choose c hc using h
  have hd : C.det ≠ 0 := norm_ne_zero_iff.mp (by rw [C.det_unit]; norm_num)
  refine ⟨∏ i, c i / C.det,fun r ↦ ?_⟩
  rw [factors,factors,← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  have hw := C.wedge (A i) r
  rw [hc] at hw
  have hs (t : Pair) : cross (c i • A' i) t = c i * cross (A' i) t := by
    simp only [cross,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hs] at hw
  rw [div_mul_eq_mul_div,hw,mul_div_cancel_left₀ _ hd]

theorem moved (h : Moves C A A') (ha : Allowed A u) :
    Allowed A' ((C.power q).act u) := by
  obtain ⟨w,hw⟩ := ha
  obtain ⟨z,hz⟩ := move_product C h
  refine ⟨conj z • (C.power (q-m)).act w,fun s ↦ ?_⟩
  obtain ⟨r,rfl⟩ := C.onto s
  rw [transport_form,hw,hz,scale_form,transport_form]
  ring

end Laughlin.Occupied.Cut
