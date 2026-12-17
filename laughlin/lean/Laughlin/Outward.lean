import Laughlin.Clock

/-! # Outgoing paths in a direction selected by the compass -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Real Set
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}
variable {C : Compass m} {a b z : X} {t : ℝ} (hb : good B C A a b)

namespace good
include hb

theorem length : arcsin (d a b) ∈ Icc 0 (π/2) :=
  ⟨Real.arcsin_nonneg.mpr hb.1.le,arcsin_le_pi_div_two _⟩

theorem travel :
    ray B a (direction B a b) (arcsin (d a b)) b := by
  rw [ray,Real.sin_arcsin (by linarith only [hb.1]) (B.area.unit _ _),
    dir_cancel B hb.1,Real.cos_arcsin]
  exact represents.atPoint _ _ _

theorem height_min (ht : t ∈ Icc 0 (arcsin (d a b))) : 1/4 ≤ cos t := by
  refine le_trans ?_ (cos_le_cos_of_nonneg_of_le_pi ht.1
    (by linarith only [hb.length.2,pi_pos]) ht.2)
  rw [Real.cos_arcsin]
  apply (Real.le_sqrt (by norm_num) (by
    have h := B.area.unit a b
    nlinarith only [hb.1,h])).mpr
  nlinarith only [hb.1,hb.2.1]

theorem separated (ht : t ∈ Icc 0 (arcsin (d a b)))
    (hz : ray B a (direction B a b) t z) (i : Fin m) (hi : 0 < d (A i) a) :
    C.ε * (d (A i) a + t) ≤ 26*d (A i) z := by
  rw [B.area.symm (A i) a] at hi ⊢
  have hπ := ht.2.trans hb.length.2
  have hp := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith only [hπ,pi_pos])
  exact ray.clearance (dir_norm B hb.1) hi hz hp (hb.height_min ht)
    C.small (hb.2.2 i) ht.1 hπ

end good

/-- The separation scale is measured down from the distance at the
first endpoint. At the reference endpoint that distance can drop by
a factor of two. -/
structure Room (C : Compass m) (s : Scale) (ℓ r D : ℝ) : Prop where
  large : 64/C.ε ≤ s.B
  scale : D ≤ C.ε/64*(r/ℓ)
  onset : 1 ≤ D

namespace Room
variable {D L l : ℝ} (H : Room C s ℓ r D)
include H

theorem bounds (hl : 0 < ℓ) (hr : ℓ ≤ r) (hL : r ≤ L) (ht : 0 ≤ t)
    (he : C.ε*(L/2+t) ≤ 26*l) :
    1 ≤ l/ℓ ∧ D ≤ l/ℓ ∧ L/ℓ ≤ s.B*(l/ℓ) ∧ 1+t/ℓ ≤ s.B*(l/ℓ) := by
  have hp := C.pos
  have hq : 0 < L := hl.trans_le (hr.trans hL)
  have hl' : 0 < l := by linarith only [he,mul_pos hp (show 0 < L/2+t by positivity)]
  have ha : D ≤ l/ℓ := H.scale.trans (by
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hl]
    linarith only [he,hl',mul_le_mul_of_nonneg_left hL hp.le,mul_nonneg hp.le ht])
  have hx : L+t ≤ s.B*l := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right H.large hl'.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith only [he,hl',mul_nonneg hp.le ht]
  rw [← mul_div_assoc]
  refine ⟨H.onset.trans ha,ha,div_le_div_of_nonneg_right (by linarith only [hx,ht]) hl.le,?_⟩
  rw [← one_mul (1:ℝ),one_mul,← div_self hl.ne',← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hx,hL,hr]) hl.le

end Room
end Laughlin.Sphere
