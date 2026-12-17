import Laughlin.PhysicalLift

/-!
# Overshoot at radii chosen before the particle number

The same positive margin works for the limit and all large systems.
For two triples the last inequality holds for the exchange as well
as the axial winding, with angles in units of π and 2π respectively.
-/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Filter Sphere Finset
open scoped RealInnerProductSpace Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {n k m j : ℕ} {K : ℝ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

open Guest Chart.Group Set
variable {f : ℝ → ℝ} {u ε : ℝ}

variable {F : ℕ → ℝ → ℝ} {q : ℝ}

def Margins (q : ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (u v w δ : ℝ) :=
  q/3 < u ∧ u < v ∧ v < w ∧ 0 < δ ∧
  q/3+δ < Guest.deficit 1 f u ∧ 1+δ < f v ∧ q+2*δ < beta q f w ∧
  ∀ᶠ n in atTop, w < (↑(n+1:ℕ):ℝ) ∧
    q/3+δ < Guest.deficit (Guest.background 3 q (n+1)) (F n) u ∧
    Guest.background 3 q (n+1)+δ < F n v

theorem Response.margin (L : Response q F f) : ∃ u v w δ, Margins q F f u v w δ := by
  obtain ⟨u,v,w,hu,hv,hw,hd,hg,ha⟩ := L.strict
  obtain ⟨δ,hδ,h⟩ := exists_between (lt_min (sub_pos.mpr hd)
    (lt_min (sub_pos.mpr hg) (half_pos (sub_pos.mpr ha))))
  obtain ⟨h₁,h₂,h₃⟩ := (lt_min_iff.mp h).imp_right lt_min_iff.mp
  have hp := (div_pos (L.laws 0).charge (by norm_num : (0:ℝ) < 3)).trans hu
  have ht : q/3+δ < Guest.deficit 1 f u := by linarith only [h₁]
  refine ⟨u,v,w,δ,hu,hv,hw,hδ,ht,by linarith only [h₂],by linarith only [h₃],?_⟩
  exact (growth.eventually (eventually_gt_atTop w)).and
    (((L.charge hp.le).eventually (lt_mem_nhds ht)).and
      (((L.point (hp.trans hv).le).sub (background_limit q)).eventually (lt_mem_nhds h₂) |>.mono
        fun _ ht ↦ by exact (add_comm _ _).trans_lt (lt_sub_iff_add_lt.mp ht)))

namespace PolarSystems

theorem winding_peak (H : PolarSystems B 1) (D : Regular B) (a : X) :
    ∃ u v w δ, Margins 1 (profile B 3 1 a) (curve 1 false) u v w δ ∧
    ∀ᶠ n in atTop, ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} {C : Chart.Affine μ d}
      (S : Chart.Section V J n (1+3)), Chart.Isometry C S →
        (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) → 1+δ < axialAngle S w := by
  have L := (H.one_lift D a).toResponse
  have L₁ : Response 1 (profile B 3 1 a) (curve 1 false) := by simpa only [Nat.cast_one] using L
  have L₂ : Response (1:ℕ) (profile B 3 (1:ℕ) a) (curve 1 false) := by simpa only [Nat.cast_one] using L₁
  obtain ⟨u,v,w,δ,h⟩ := L₁.margin
  have hm := h
  obtain ⟨hu,hv,hw,hδ,_,_,hb,_⟩ := hm
  have hp := ((div_pos (L₁.laws 0).charge (by norm_num : (0:ℝ) < 3)).trans hu).trans (hv.trans hw)
  refine ⟨u,v,w,δ,h,?_⟩
  filter_upwards [Response.winding (B := B) (m := 1) (a := a) (f := curve 1 false) L₂ hp.le hδ] with n hn
  intro E _ _ _ V J C S U sk
  have he := (abs_lt.mp (hn S U sk)).1
  rw [Nat.cast_one] at he
  linarith only [hb,he]

theorem exchange_peak (H : PolarSystems B 0) (D : Regular B) (a : X) :
    ∃ u v w δ, Margins 3 (profile B 3 3 a) (curve 0 true) u v w δ ∧
    ∀ᶠ n in atTop, ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {V : Submodule ℝ E} {J : E →L[ℝ] E} {C : Chart.Affine μ d}
      (S : Chart.Section V J n (3+3)), Chart.Isometry C S →
        (∀ x y, ⟪J x,y⟫ = -⟪x,J y⟫) →
          3+δ < axialAngle S w ∧ 3+δ < exchangeAngle S w := by
  have L := (H.three_lift D a).toResponse
  have L' : Response 3 (profile B 3 3 a) (curve 0 true) := by simpa only [Nat.cast_ofNat] using L
  obtain ⟨u,v,w,δ,h⟩ := L'.margin
  have hm := h
  obtain ⟨hu,hv,hw,hδ,_,_,hb,_⟩ := hm
  have hp : 0 < w := by linarith only [hu,hv,hw]
  refine ⟨u,v,w,δ,h,?_⟩
  filter_upwards [L.winding hp.le hδ,L'.exchange hp.le hδ] with n hn he
  intro E _ _ _ V J C S U sk
  have hw' := (abs_lt.mp (hn S U sk)).1
  rw [Nat.cast_ofNat] at hw'
  exact ⟨by linarith only [hb,hw'],by linarith only [hb,(abs_lt.mp (he S U sk)).1]⟩

end PolarSystems
end Laughlin.Rim
