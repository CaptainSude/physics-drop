import Laughlin.GlobeRing

/-! # Rotations act by multiplication on the second chart coordinate -/
noncomputable section
namespace Laughlin.Occupied.Globe
open MeasureTheory Real Transport.Orbital Turn
open scoped ComplexConjugate
local notation "br" => Transport.Orbital.inner
variable {r s : Pair} {z c : ℂ}
variable (A C : Turn) (a x y : Point)
variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} (R : Sphere.Angle ν) (t : Θ)

theorem act_comp : act (A.compose C) x = act A (act C x) :=
  (act_pt A (preserve_unit C x.property.1)).symm

def diagonal := aligned Turn.left pole.property.1 (R.p t) (R.unit t)

theorem diagonal_apply (r : Pair) : (diagonal R t).f r = pair (r false) (R.p t * r true) := by
  change pair (br Turn.left r) (R.p t * br (mate Turn.left) r) = _
  simp [Turn.left,pair,Transport.Orbital.inner,mate]

def orbit := (frame a).back.compose ((diagonal R t).compose (frame a))

def rotate := action (orbit a R t)

theorem at_chart : chart a (rotate a R t x) =
    pt (pair ((chart a x).val false) (R.p t * (chart a x).val true)) := by
  rw [rotate,action_apply,orbit,act_comp,act_comp,chart,act_forward,← diagonal_apply]
  rfl

theorem measurable_rotation : Measurable (fun p : Θ × Point ↦ rotate a R p.1 p.2) := by
  have hm : Measurable (fun p : Θ × Point ↦ chart a p.2) :=
    (measurable_act _).comp measurable_snd
  have he (p : Θ × Point) : rotate a R p.1 p.2 =
      act (frame a).back (pt (pair ((chart a p.2).val false)
        (R.p p.1 * (chart a p.2).val true))) := by
    rw [← at_chart,chart,act_back]
  simp_rw [he]
  exact (measurable_act _).comp (measurable_pt.comp (measurable_pair ((component false).comp hm)
    ((R.meas.comp measurable_fst).mul ((component true).comp hm))))

theorem bound : chord a (rotate a R t x) = chord a x := by
  rw [← norm_v,← norm_v,v,v,at_chart,← diagonal_apply,
    pt_val (preserve_unit _ (chart a x).property.1),Pi.smul_apply,smul_eq_mul,norm_mul,
    phase_unit (preserve_unit _ (chart a x).property.1),one_mul,diagonal_apply]
  change ‖R.p t * _‖ = _
  rw [norm_mul,R.unit,one_mul]

theorem angular (h : chord a x < 1) : v a (rotate a R t x) = R.p t * v a x := by
  have he : 0 < Sphere.height (chord a x) := Sphere.height_pos (norm_nonneg _) h
  rw [v,v,at_chart,← diagonal_apply,fixed_first he (preserve_unit _ (chart a x).property.1)
    (by rw [diagonal_apply]; exact height a x),diagonal_apply]
  rfl

end Laughlin.Occupied.Globe
