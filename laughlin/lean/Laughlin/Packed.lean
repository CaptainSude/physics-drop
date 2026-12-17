import Laughlin.CompactResolvent
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Packing the state and its derivatives into one Hilbert space -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Set Motion Finset
open scoped Topology RealInnerProductSpace

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m : ℕ} {W : Y → ℝ}
  {u v : Y → ℂ} {S : Sobolev ν m}

abbrev Packed (ν : Measure Y) (m : ℕ) := PiLp 2 (fun _ : Fin (m+1) ↦ Lp ℂ 2 ν)
def first (ν : Measure Y) (m : ℕ) : Packed ν m →L[ℝ] Lp ℂ 2 ν :=
  PiLp.proj 2 _ 0

def slot (S : Sobolev ν m) (u : Y → ℂ) : Fin (m+1) → (Y → ℂ) :=
  Fin.cons u (fun (i : Fin m) x ↦ S.d u x i)

@[simp] theorem slot_zero (S : Sobolev ν m) (u : Y → ℂ) : S.slot u 0 = u := rfl
@[simp] theorem slot_succ (S : Sobolev ν m) (u : Y → ℂ) (i : Fin m) (x : Y) :
    S.slot u i.succ x = S.d u x i := by simp [slot]

def pack (S : Sobolev ν m) (W : Y → ℝ) (u : Y → ℂ) : Packed ν m :=
  WithLp.toLp 2 (fun i ↦ vector ν W (S.slot u i))

theorem first_pack (S : Sobolev ν m) (W : Y → ℝ) (u : Y → ℂ) :
    first ν m (S.pack W u) = vector ν W u := rfl

/-- A representative of the graph of the weak derivative after multiplication
of all m+1 components by the very same square root. -/
def Record (S : Sobolev ν m) (W : Y → ℝ) (u : Y → ℂ) (z : Packed ν m) :=
  S.h1 u ∧ ∀ i, ∀ᵐ x ∂ν, z i x = liftFn W (S.slot u i) x

theorem slot_meas (hu : S.h1 u) (i) : Measurable (S.slot u i) := by
  cases i using Fin.cases with
  | zero => exact S.meas hu
  | succ i => simpa [slot] using S.dmeas hu i

theorem slot_integral (hw : Measurable W) (hp : ∀ x, 0 < W x)
    (hu : S.Domain W u) (i) : Integrable (fun x ↦ W x * ‖S.slot u i x‖^2) ν := by
  cases i using Fin.cases with
  | zero => exact hu.state
  | succ i =>
    apply hu.grad.mono' (hw.mul ((slot_meas hu.regular i.succ).norm.pow_const 2)).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp _).le (sq_nonneg _)),slot_succ]
    apply mul_le_mul_of_nonneg_left _ (hp _).le
    exact single_le_sum (f := fun j ↦ ‖S.d u x j‖^2) (fun _ _ ↦ sq_nonneg _) (mem_univ _)

theorem pack_record (hw : Measurable W) (hp : ∀ x, 0 < W x)
    (hu : S.Domain W u) : S.Record W u (S.pack W u) := by
  classical
  refine ⟨hu.regular,fun i ↦ ?_⟩
  have h : MemLp (liftFn W (S.slot u i)) 2 ν := by
    rw [memLp_two_iff_integrable_sq_norm (lift_meas hw (slot_meas hu.regular _)).aestronglyMeasurable]
    simp_rw [lift_sq hp]
    exact slot_integral hw hp hu _
  change ∀ᵐ x ∂ν, vector ν W (S.slot u i) x = _
  rw [vector,dif_pos h]
  exact h.coeFn_toLp

variable {z z' : Packed ν m}

theorem Record.unique (h : S.Record W u z) (h' : S.Record W u z') : z = z' := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [h.2 i, h'.2 i] with x hx hx'
  exact hx.trans hx'.symm

theorem Record.int (h : S.Record W u z) (hp : ∀ x, 0 < W x) (i) :
    Integrable (fun x ↦ W x * ‖S.slot u i x‖^2) ν := by
  have he := (memLp_two_iff_integrable_sq_norm (Lp.memLp (z i)).aestronglyMeasurable).mp (Lp.memLp (z i))
  apply he.congr
  filter_upwards [h.2 i] with x hx
  rw [hx,lift_sq hp]

theorem Record.domain (h : S.Record W u z) (hp : ∀ x, 0 < W x) : S.Domain W u := by
  refine ⟨h.1,h.int hp 0,?_⟩
  have ht := integrable_finset_sum univ (fun (i : Fin m) _ ↦ h.int hp i.succ)
  simpa only [norms,mul_sum,slot_succ] using ht

theorem Record.norm (h : S.Record W u z) (hp : ∀ x, 0 < W x) : ‖z‖^2 = S.total W u := by
  have he (i) : ‖z i‖^2 = ∫ x, W x * ‖S.slot u i x‖^2 ∂ν := by
    rw [l2_sq]
    apply integral_congr_ae
    filter_upwards [h.2 i] with x hx
    rw [hx,lift_sq hp]
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,(h.domain hp).split,he]
  simp_rw [he]
  rw [← integral_finset_sum _ (fun (i : Fin m) _ ↦ h.int hp i.succ)]
  simp only [slot_zero,slot_succ,energy,norms,mul_sum,mass]

end Laughlin.Weighted.Sobolev
