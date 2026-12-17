import Laughlin.Azimuth

/-! # Bounding the solid angle of a forbidden direction by disjoint rotations -/
noncomputable section
namespace Laughlin.Sphere
open MeasureTheory Set Finset
variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m : ℕ} {A : Fin m → X} {s : Scale}

theorem Angle.realize [IsProbabilityMeasure ν] (R : Angle ν) {p : ℂ} (hp : ‖p‖ = 1) :
    ∃ t, R.p t = p := by
  obtain ⟨s,_⟩ := (Filter.Eventually.of_forall (f := ae ν) fun _ ↦ trivial).exists
  obtain ⟨e,_,h⟩ := R.spin (p / R.p s) (by rw [norm_div,hp,R.unit,div_one])
  exact ⟨e s,by rw [h,div_mul_cancel₀ _ (R.ne s)]⟩

def narrow (B : Axes μ d R) (a : X) (p : ℂ) (ε : ℝ) :=
  {y | 0 < d a y ∧ d a y < 1 ∧ ‖direction B a y-p‖ < ε}

theorem narrow_meas (B : Axes μ d R) (a : X) (p : ℂ) (ε : ℝ) :
    MeasurableSet (narrow B a p ε) := by
  have hd := (B.area.area a).meas
  have hv := B.meas a
  have h : Measurable (fun y ↦ ‖direction B a y - p‖) := by
    unfold direction; fun_prop
  exact (measurableSet_lt measurable_const hd).inter
    ((measurableSet_lt hd measurable_const).inter (measurableSet_lt h measurable_const))

theorem narrow_mass [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (B : Axes μ d R) (C : Compass m) (a : X) (p : ℂ) :
    ((8*m+1:ℕ):ℝ) * μ.real (narrow B a p C.ε) ≤ 1 := by
  choose t ht using fun i ↦ R.realize (C.norm i)
  let S := narrow B a p C.ε
  let f i := B.rot a (t i) ⁻¹' S
  have hm (i) : MeasurableSet (f i) :=
    (narrow_meas B _ _ _).preimage (B.rot a (t i)).measurable
  have hv (i) : μ.real (f i) = μ.real S :=
    (B.preserve a (t i)).measureReal_preimage (narrow_meas B _ _ _).nullMeasurableSet
  have ha : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    obtain ⟨hl,hu,h₁⟩ := hi
    have h₂ := hj.2.2
    rw [B.dist] at hl hu
    rw [dir_phase B a y hu,ht] at h₁ h₂
    have h := dist_triangle (C.p i * direction B a y) p (C.p j * direction B a y)
    simp only [dist_eq_norm] at h
    rw [← sub_mul,norm_mul,dir_norm B hl,mul_one,norm_sub_rev p] at h
    linarith only [h₁,h₂,h,C.apart _ _ hij]
  have he := (measureReal_iUnion_fintype (μ := μ) ha hm).symm.le.trans measureReal_le_one
  simpa only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using he

end Laughlin.Sphere
