import Laughlin.ArcSplit

/-! # A horizontal spinor for an arbitrary twice differentiable curve -/
noncomputable section
namespace Laughlin.Spin.Arc
open Transport Transport.Orbital Finset Real
open scoped ComplexConjugate Topology
local notation "br" => Transport.Orbital.inner
variable {q k n : ℕ} {u v w : Pair} {x y z : Block q}
open Chart Braid MeasureTheory Complex
variable {a b : ℝ → Pair} {t : ℝ} {p : ℝ → ℂ} {j : WithTop ℕ∞}

theorem regular (hp : ContDiff ℝ 2 p) : ContDiff ℝ 2 (fun t ↦ spinor (p t)) := by
  have hm : ContDiff ℝ 2 (fun t ↦ metric (p t)) := by
    simp only [metric,← Complex.sq_norm]
    exact contDiff_const.add (hp.norm_sq ℂ)
  have hf : ContDiff ℝ 2 (fun t ↦ (first (p t):ℂ)) :=
    ofRealCLM.contDiff.comp ((hm.sqrt (fun _ ↦ (metric_pos _).ne')).inv
      (fun _ ↦ (liftRadius_pos _).ne'))
  apply contDiff_pi.mpr
  rintro (_|_)
  · exact hf
  exact hp.mul hf

theorem normalized (z : ℂ) : br (spinor z) (spinor z) = 1 := by
  rw [self,size,spinor_mass,spinor_mass]
  simp

theorem smooth_pair (ha : ContDiff ℝ j a) (hb : ContDiff ℝ j b) :
    ContDiff ℝ j (fun t ↦ br (a t) (b t)) := by
  have he i : ContDiff ℝ j (fun t ↦ conj (a t i) * b t i) :=
    (conjCLE.contDiff.comp (contDiff_pi.mp ha i)).mul (contDiff_pi.mp hb i)
  exact (he false).add (he true)

theorem pair_deriv (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun s ↦ br (a s) (b s)) (br u (b t) + br (a t) v) t := by
  have he i : HasDerivAt (fun s ↦ conj (a s i) * b s i)
      (conj (u i)*b t i + conj (a t i)*v i) t :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp ha i)).mul (hasDerivAt_pi.mp hb i)
  exact ((he false).add (he true)).congr_deriv (by unfold Transport.Orbital.inner; ring)

theorem radial_zero (ha : ContDiff ℝ 2 a) (hu : ∀ s, br (a s) (a s) = 1) (t : ℝ) :
    (br (a t) (deriv a t)).re = 0 := by
  have hd := (ha.differentiable (by norm_num) t).hasDerivAt
  have he := pair_deriv hd hd
  simp only [hu] at he
  have hf := he.unique (hasDerivAt_const t _)
  rw [flip (a t)] at hf
  have hh := congrArg Complex.re hf
  simp only [add_re,conj_re,zero_re] at hh
  linarith

end Laughlin.Spin.Arc
