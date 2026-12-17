import Laughlin.Packed

/-! # Linear structure of the weighted domain using ordinary weak derivatives -/
noncomputable section
namespace Laughlin.Weighted.Sobolev
open MeasureTheory Filter Set Motion

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {m : ℕ} {W : Y → ℝ}
  {u v : Y → ℂ} {S : Sobolev ν m} {z z' : Packed ν m}

/-- Ordinary linearity and independence of representatives. Real scalars
suffice after taking the underlying real Hilbert space. -/
structure Rules (S : Sobolev ν m) : Prop where
  zero : S.h1 0
  d_zero : S.d 0 =ᵐ[ν] 0
  add : ∀ {u v}, S.h1 u → S.h1 v → S.h1 (u+v)
  d_add : ∀ {u v}, S.h1 u → S.h1 v → S.d (u+v) =ᵐ[ν] S.d u + S.d v
  smul : ∀ (r : ℝ) {u}, S.h1 u → S.h1 (r • u)
  d_smul : ∀ (r : ℝ) {u}, S.h1 u → S.d (r • u) =ᵐ[ν] r • S.d u
  respect : ∀ {u v}, S.h1 u → S.h1 v → u =ᵐ[ν] v → S.d u =ᵐ[ν] S.d v

namespace Rules
variable (L : S.Rules)
include L

theorem record_zero (W : Y → ℝ) : S.Record W 0 0 := by
  refine ⟨L.zero,fun i ↦ ?_⟩
  filter_upwards [Lp.coeFn_zero ℂ 2 ν,L.d_zero] with x hx hdx
  change (0 : Lp ℂ 2 ν) x = _
  cases i using Fin.cases <;> simp only [hx,liftFn,slot_zero,slot_succ,hdx,Pi.zero_apply,mul_zero]

theorem record_add (hu : S.Record W u z) (hv : S.Record W v z') :
    S.Record W (u+v) (z+z') := by
  refine ⟨L.add hu.1 hv.1,fun i ↦ ?_⟩
  filter_upwards [Lp.coeFn_add (z i) (z' i),hu.2 i,hv.2 i,L.d_add hu.1 hv.1] with x hx ha hb hd
  change (z i + z' i) x = _
  rw [hx,Pi.add_apply,ha,hb]
  cases i using Fin.cases <;> simp only [liftFn,slot_zero,slot_succ,hd,Pi.add_apply,mul_add]

theorem record_smul (r : ℝ) (hu : S.Record W u z) : S.Record W (r • u) (r • z) := by
  refine ⟨L.smul r hu.1,fun i ↦ ?_⟩
  filter_upwards [Lp.coeFn_smul r (z i),hu.2 i,L.d_smul r hu.1] with x hx ha hd
  change (r • z i) x = _
  rw [hx,Pi.smul_apply,ha]
  cases i using Fin.cases <;> simp only [liftFn,slot_zero,slot_succ,hd,Pi.smul_apply,
    Complex.real_smul] <;> ring

def graph (W : Y → ℝ) : Submodule ℝ (Packed ν m) where
  carrier := {z | ∃ u, S.Record W u z}
  zero_mem' := ⟨_,L.record_zero W⟩
  add_mem' := by rintro _ _ ⟨u,hu⟩ ⟨v,hv⟩; exact ⟨_,L.record_add hu hv⟩
  smul_mem' := by rintro r _ ⟨u,hu⟩; exact ⟨_,L.record_smul r hu⟩

theorem graph_range (hw : Measurable W) (hp : ∀ x, 0 < W x) (z : Packed ν m) :
    z ∈ L.graph W ↔ ∃ u, S.Domain W u ∧ S.pack W u = z := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,hu.domain hp,(pack_record hw hp (hu.domain hp)).unique hu⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨_,pack_record hw hp hu⟩

theorem single (hp : ∀ x, 0 < W x) : InjOn (first ν m) (L.graph W) := by
  rintro z ⟨u,hu⟩ z' ⟨v,hv⟩ he
  change z 0 = z' 0 at he
  have he' : u =ᵐ[ν] v := by
    filter_upwards [hu.2 0,hv.2 0] with x hx hy
    rw [he,hy,liftFn,liftFn,slot_zero,slot_zero] at hx
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp x)).ne') hx).symm
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [hu.2 i,hv.2 i,he',L.respect hu.1 hv.1 he'] with x hx hy hx' hd
  rw [hx,hy]
  cases i using Fin.cases <;> simp only [liftFn,slot_zero,slot_succ,hx',hd]

end Rules
end Laughlin.Weighted.Sobolev
