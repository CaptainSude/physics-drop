import Laughlin.ArcFlat
import Laughlin.ArcEstimates

/-! # A compactness bound on spinor derivatives independent of tensor degree -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}
open Chart Braid MeasureTheory Complex
variable {a b : ℝ → Pair} {t : ℝ} {p : ℝ → ℂ} {j : WithTop ℕ∞}
open Set
variable {B C : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Budget (a : ℝ → Pair) (B : ℝ) : Prop where
  large : 1 ≤ B
  first : ∀ t ∈ Icc (0:ℝ) 1, size (deriv a t) ≤ B
  second : ∀ t ∈ Icc (0:ℝ) 1, size (deriv (deriv a) t) ≤ B
  cross : ∀ t ∈ Icc (0:ℝ) 1, ‖br (a t) (deriv (deriv a) t)‖ ≤ B

theorem d₁ (ha : ContDiff ℝ 2 a) (u : ℝ) : HasDerivAt a (deriv a u) u :=
  (ha.differentiable (by norm_num) u).hasDerivAt

theorem once (ha : ContDiff ℝ 2 a) : ContDiff ℝ 1 (deriv a) :=
  ((contDiff_succ_iff_deriv (n:=1)).mp ha).2.2

theorem d₂ (ha : ContDiff ℝ 2 a) (u : ℝ) :
    HasDerivAt (deriv a) (deriv (deriv a) u) u :=
  ((once ha).differentiable le_rfl u).hasDerivAt

theorem bounded (ha : ContDiff ℝ 2 a) : ∃ B, Budget a B := by
  have hf := (once ha).continuous
  have hg := (once ha).continuous_deriv le_rfl
  have hb {f : ℝ → Pair} (hc : Continuous f) :
      Continuous (fun s ↦ size (f s)) :=
    (((continuous_apply false).comp hc).norm.pow 2).add
      (((continuous_apply true).comp hc).norm.pow 2)
  have hu : Continuous (fun s ↦ br (a s) (deriv (deriv a) s)) :=
    (smooth_pair (ha.of_le (zero_le _)) (contDiff_zero.mpr hg)).continuous
  have hi := isCompact_Icc (a := (0:ℝ)) (b := 1)
  obtain ⟨c,hc⟩ := hi.exists_bound_of_continuousOn (hb hf).continuousOn
  obtain ⟨d,hd⟩ := hi.exists_bound_of_continuousOn (hb hg).continuousOn
  obtain ⟨e,he⟩ := hi.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨max (max 1 c) (max d e), (le_max_left ..).trans (le_max_left ..),?_,?_,?_⟩
  · exact fun s hs ↦ (Real.le_norm_self _).trans ((hc s hs).trans
      ((le_max_right ..).trans (le_max_left ..)))
  · exact fun s hs ↦ (Real.le_norm_self _).trans ((hd s hs).trans
      ((le_max_left ..).trans (le_max_right ..)))
  exact fun s hs ↦ (he s hs).trans ((le_max_right ..).trans (le_max_right ..))

end Laughlin.Spin.Arc
