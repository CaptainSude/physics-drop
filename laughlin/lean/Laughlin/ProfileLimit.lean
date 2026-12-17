import Laughlin.RealConvergence
import Laughlin.Overscreening

/-!
# The physical profiles on fixed magnetic intervals

The extension outside the physical range in Guest.profile is constant.
Consequently the assertions about derivatives use positive open radii.
The analytic continuations themselves converge across the origin.
-/
noncomputable section
namespace Laughlin.Rim
open Filter Set
open scoped Topology

structure ProfileLimit (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  smooth : Differentiable ℝ f
  compact : ∀ M, TendstoUniformlyOn F f atTop (Icc 0 M)
  derivatives : ∀ j u M, 0 < u → TendstoUniformlyOn (fun n ↦ iteratedDeriv j (F n))
    (iteratedDeriv j f) atTop (Icc u M)

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {m : ℕ} {C g u : ℝ}

theorem ignore_prefix {s : Set ℝ} (k : ℕ)
    (h : TendstoUniformlyOn (fun n ↦ F (n+k)) f atTop s) :
    TendstoUniformlyOn F f atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  obtain ⟨L,hL⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h ε he)
  filter_upwards [eventually_ge_atTop (L+k)] with n hn
  simpa only [Nat.sub_add_cancel (show k ≤ n by omega)] using hL (n-k) (by omega)

theorem Uniform.profiles (H : Uniform m C g) (p : Bool) (k : ℕ)
    (h : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) (size p n : ℝ), F (n+k) x = finiteCurve m p n x) :
    ProfileLimit F (curve m p) := by
  refine ⟨H.smooth p,fun M ↦ ignore_prefix k ((H.curves p M).congr ?_),?_⟩
  · filter_upwards [h,(size_large p).eventually (eventually_ge_atTop M)] with n hn ht
    exact fun _ hx ↦ (hn _ ⟨hx.1,hx.2.trans ht⟩).symm
  intro j a M ha
  apply ignore_prefix k
  apply (H.real_all p j (Icc a M) isCompact_Icc).congr
  filter_upwards [h,(size_large p).eventually (eventually_gt_atTop M)] with n hn ht
  intro x hx
  have hl : finiteCurve m p n =ᶠ[𝓝 x] F (n+k) := by
    filter_upwards [Ioo_mem_nhds (ha.trans_le hx.1) (hx.2.trans_lt ht)] with y hy
    exact (hn _ ⟨hy.1.le,hy.2.le⟩).symm
  exact hl.iteratedDeriv_eq j

namespace ProfileLimit
variable (L : ProfileLimit F f)
include L

theorem point (hu : 0 ≤ u) : Tendsto (fun n ↦ F n u) atTop (𝓝 (f u)) :=
  (L.compact u).tendsto_at ⟨hu,le_rfl⟩

theorem first (hu : 0 < u) : Tendsto (fun n ↦ deriv (F n) u) atTop (𝓝 (deriv f u)) := by
  simpa only [iteratedDeriv_one] using (L.derivatives 1 u u hu).tendsto_at ⟨le_rfl,le_rfl⟩

end ProfileLimit
end Laughlin.Rim
