import Laughlin.SphereTransform

/-! # Real derivatives on compact intervals -/
noncomputable section
namespace Laughlin.Rim
open Filter Set
open scoped Topology

def realPart (f : ℂ → ℂ) := fun x : ℝ ↦ (f x).re
variable {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {C g : ℝ} {m : ℕ}

theorem restrict_derivatives (hf : Differentiable ℂ f) (j : ℕ) :
    iteratedDeriv j (realPart f) = realPart (iteratedDeriv j f) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    have he : deriv (realPart f) = realPart (deriv f) := by
      funext x
      exact (hf (x:ℂ)).hasDerivAt.real_of_complex.deriv
    rw [iteratedDeriv_succ',he,iteratedDeriv_succ',ih (fun z ↦ (hf.analyticAt z).deriv.differentiableAt)]

theorem NormalLimit.compact (L : NormalLimit F f) (s : Set ℝ) (hs : IsCompact s) :
    TendstoUniformlyOn (fun n ↦ realPart (F n)) (realPart f) atTop s := by
  have hk := hs.image Complex.continuous_ofReal
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
    (L.groups.mono (subset_univ _))
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε he] with n hn
  intro x hx
  apply lt_of_le_of_lt _ (hn _ (mem_image_of_mem _ hx))
  rw [Real.dist_eq,dist_eq_norm]
  exact Complex.abs_re_le_norm (f x - F n x)

theorem Uniform.real_all (H : Uniform m C g) (p : Bool) (j : ℕ) (s : Set ℝ) (hs : IsCompact s) :
    TendstoUniformlyOn (fun n ↦ iteratedDeriv j (finiteCurve m p n))
      (iteratedDeriv j (curve m p)) atTop s := by
  have he n : finiteCurve m p n = realPart (continuation m p n) := by
    funext x; rw [realPart,restrict,Complex.ofReal_re]
  have L := H.normal p
  simp only [he,restrict_derivatives (L.each _),show curve m p = realPart (extension m p) from rfl,
    restrict_derivatives L.holomorphic]
  exact (L.all j).compact s hs

theorem Uniform.smooth (H : Uniform m C g) (p : Bool) (x : ℝ) :
    DifferentiableAt ℝ (curve m p) x :=
  ((H.normal p).holomorphic (x:ℂ)).hasDerivAt.real_of_complex.differentiableAt

theorem Uniform.curves (H : Uniform m C g) (p : Bool) (M : ℝ) :
    TendstoUniformlyOn (finiteCurve m p) (curve m p) atTop (Icc 0 M) := by
  simpa using H.real_all p 0 (Icc 0 M) isCompact_Icc

theorem Uniform.derivatives (H : Uniform m C g) (p : Bool) (u : ℝ) :
    Tendsto (fun n ↦ deriv (finiteCurve m p n) u) atTop (𝓝 (deriv (curve m p) u)) := by
  simpa only [iteratedDeriv_one] using
    (H.real_all p 1 {u} isCompact_singleton).tendsto_at (mem_singleton u)

end Laughlin.Rim
