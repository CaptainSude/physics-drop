import Laughlin.UniformScreening

/-! # Changing the cap radius in the measured charge -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Sphere Tracer Tracer.Plasma Real Filter Finset
open scoped ENNReal Topology

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {r ℓ : ℝ} {n m N : ℕ} {A : Fin m → X} {K u : ℝ}
variable {δ E t : ℝ}

theorem Observed.weaken (H : Observed B N A r E) (h : E ≤ t) :
    Observed B N A r t := by
  refine ⟨fun x hx ↦ (H.bulk x hx).trans h,fun i ↦ (H.charge i).trans h,?_⟩
  intro i γ v hg a ha
  have hv : 0 ≤ v := by
    obtain ⟨x,⟨F⟩⟩ := hg
    exact (norm_nonneg _).trans (F.speed a)
  obtain ⟨z,hz,hb⟩ := H.slope i γ v hg a ha
  exact ⟨z,hz,hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (sqrt_nonneg _)) hv)⟩

variable [IsProbabilityMeasure μ]

theorem electron_total (G : SphereArea μ d) (A : Fin m → X) (hN : 0 < N) :
    ∫ x, electron μ d N A x ∂volumeN μ N = N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact (marginal_rho G A n).total G

theorem electron_int (G : SphereArea μ d) (A : Fin m → X) (hN : 0 < N) :
    Integrable (electron μ d N A) (volumeN μ N) :=
  Integrable.of_integral_ne_zero (by rw [electron_total G A hN]; positivity)

theorem Observed.annulus (H : Observed B N A r E) (hN : 0 < N) (he : 0 ≤ E)
    (ht : r ≤ t) (hd : r+t < δ) (ha : Apart d δ A) (i : Fin m) :
    |missing μ d N A i t - missing μ d N A i r| ≤
      E * (volumeN μ N).real (Sphere.cap d (A i) t) := by
  let s := Sphere.cap d (A i) t
  let g := Sphere.cap d (A i) r
  have hb : g ⊆ s := fun _ h ↦ le_trans h ht
  have hi : Integrable (fun x ↦ level N m - electron μ d N A x) (volumeN μ N) :=
    (integrable_const (level N m)).sub (electron_int B.area A hN)
  rw [missing,missing,← integral_diff (cap_meas B.area _ _) hi.integrableOn hb,
    ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) ?_).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono (show s \ g ⊆ s from fun _ h ↦ h.1)) he)
  intro x hx
  rw [Real.norm_eq_abs,abs_sub_comm]
  apply H.bulk
  intro j
  by_cases hij : i = j
  · subst j; exact lt_of_not_ge hx.2
  have h₁ : d (A i) x ≤ t := hx.1
  linarith only [ha i j hij,B.area.triangle (A i) x (A j),B.area.symm x (A j),h₁,hd]

theorem Observed.enlarge (H : Observed B N A r E) (hN : 0 < N) (he : 0 ≤ E)
    (h₀ : 0 < r) (ht : r ≤ t) (hd : r+t < δ) (hu : δ ≤ 1) (ha : Apart d δ A) :
    Observed B N A t (E*(1+(√N*δ)^2)) := by
  have hb := H.weaken (le_mul_of_one_le_right he (le_add_of_nonneg_right (sq_nonneg (√N*δ))))
  refine ⟨fun _ h ↦ hb.bulk _ fun i ↦ ht.trans_lt (h i),?_,hb.slope⟩
  intro i
  have ht' := h₀.trans_le ht
  have hh : t ≤ δ := by linarith
  have h := H.annulus hN he ht hd ha i
  rw [areaN,Sphere.cap,B.area.cap _ _ ht' (hh.trans hu)] at h
  apply (abs_sub_le _ (missing μ d N A i r) _).trans
  rw [mul_add,mul_one,mul_pow,sq_sqrt (Nat.cast_nonneg _),add_comm E]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht'.le hh 2) (Nat.cast_nonneg _)) he)) (H.charge i)

end Laughlin.Transport
