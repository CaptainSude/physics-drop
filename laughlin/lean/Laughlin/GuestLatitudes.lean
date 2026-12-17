import Laughlin.GuestRay

/-! # The marginal depends only on the latitude -/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}
variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem covariant (B : Axes μ d R) (a : X) (k q : ℝ) (v : Θ) (x : Fin n → X) :
    W d k q a (B.rot a v ∘ x) = W d k q a x := by
  simp only [W,reservoir,insertion,Function.comp_apply,B.turn,B.dist]

theorem latitude (B : Axes μ d R) (a : X) (k q : ℝ) (n : ℕ)
    (he : d a x = d a y) :
    density μ d k q a n x = density μ d k q a n y := by
  obtain ⟨v,hv⟩ := B.latitude he
  have hp : MeasurePreserving (fun x ↦ B.rot a v ∘ x) (configMeasure μ n) (configMeasure μ n) :=
    measurePreserving_pi _ _ (fun _ ↦ B.preserve a v)
  have hw (z : Fin n → X) :
      W d k q a (Fin.cons y (B.rot a v ∘ z)) = W d k q a (Fin.cons x z) := by
    have he' : B.rot a v ∘ (Fin.cons x z : Fin (n+1) → X) =
        Fin.cons (B.rot a v x) (B.rot a v ∘ z) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [← covariant B a k q v (Fin.cons x z),he',cons_W,cons_W,B.dist,he]
    simp only [insertion,at_zero B.area hv]
  have hm : Measurable (fun z : Fin n → X ↦ W d k q a (Fin.cons y z)) :=
    (measurable_W B.area k q a _).comp (meas_cons_fixed _)
  have he' := integral_map hp.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := (configMeasure μ n).map (fun z ↦ B.rot a v ∘ z)))
  rw [hp.map_eq] at he'
  simp_rw [hw] at he'
  rw [density,density,marginalize,marginalize,he']

theorem profile_at (B : Axes μ d R) (k q : ℝ) (a x : X) (n : ℕ) :
    profile B k q a n (↑(n+1:ℕ)*square d a x) = density μ d k q a n x := by
  rw [profile, mul_div_cancel_left₀ _ (by positivity),radial]
  apply latitude B a k q
  rw [level B a,clip_eq (Dilation.range B a x),square,sqrt_sq ((B.area.area _).nn _)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem normalized (n : ℕ) (hu : u ∈ Icc (0:ℝ) ↑(n+1:ℕ)) :
    u / ↑(n+1:ℕ) ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg hu.1 (by positivity),(div_le_one (by positivity)).mpr hu.2⟩

omit [IsProbabilityMeasure μ] in
theorem along_square (B : Axes μ d R) (a : X) (n : ℕ) (hu : u ∈ Icc (0:ℝ) ↑(n+1:ℕ)) :
    square d a (along B a (u / ↑(n+1:ℕ))) = u / ↑(n+1:ℕ) := by
  rw [square,level B a,clip_eq (normalized n hu),sq_sqrt (normalized n hu).1]

end Laughlin.Guest
