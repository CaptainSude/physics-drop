import Laughlin.JetLine

/-! # Pointwise electronic input to the tracer form -/
noncomputable section
namespace Laughlin.Jets
open MeasureTheory Finset Tracer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {m N q : ℕ} {X : Type*} {d : X → X → ℝ} {A : Fin m → X}

theorem Evaluation.zero_iff (F : Evaluation V q d A) (x) :
    F.pin x = 0 ↔ F.projection x = 0 := by
  rw [projection,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm (a := x),
    Submodule.starProjection_eq_self_iff,LinearMap.mem_ker,pin,
    sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [sq_eq_zero_iff,norm_eq_zero,mem_univ,true_implies]
  exact ⟨fun h ↦ funext h,fun h i ↦ congrFun h i⟩

variable [MeasurableSpace X] {μ : Measure X} {K R ℓ ε : ℝ}
  {E Y H Z : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {T : E →ₗ[ℝ] Y} {D : (Fin m → X) → E →ₗ[ℝ] Y}
  {L : Lift μ m T H Z}

attribute [local instance] Ordinary.normed Ordinary.inner Ordinary.finite

theorem Ordinary.zero_iff (P : Ordinary d N A L) (x) :
    P.energy x = 0 ↔ x ∈ L.zeroSpace := by
  rw [← L.kernel,energy,Lift.jetEnergy,add_eq_zero_iff_of_nonneg (sq_nonneg _) (P.point_nn x),
    add_eq_zero_iff_of_nonneg (sq_nonneg _) (L.jet_nn x)]
  obtain ⟨k,v,h,h'⟩ := P.trace x
  rw [h,h',sum_eq_zero_iff_of_nonneg (f := fun i ↦ P.one.pin (v i)) (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _),
    sum_eq_zero_iff_of_nonneg (f := fun i ↦ P.one.projection (v i)) (fun _ _ ↦ sq_nonneg _)]
  simp only [Evaluation.zero_iff]

/-- Values of the orthogonal mass and electronic energy at a fixed list,
read in any orthonormal frame for the full electronic Fock space. -/
structure Slice (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (A : Fin m → X)
    (T : E →ₗ[ℝ] Y) (f p : ℝ) where
  H : Type
  Z : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [finite : FiniteDimensional ℝ H]
  [out : NormedAddCommGroup Z]
  [outSpace : NormedSpace ℝ Z]
  L : Lift μ m T H Z
  ordinary : Ordinary d N A L
  sector : NumberSector L.zeroSpace N m
  u : H
  number : u ∈ sector.space
  off : f = ‖u-sector.project u‖^2
  potential : p = ordinary.energy u

attribute [local instance] Slice.normed Slice.inner Slice.finite Slice.out Slice.outSpace

variable {f p : ℝ}

theorem Slice.zero (S : Slice μ d N A T f p) : p = 0 ↔ f = 0 := by
  simp only [S.off,S.potential]
  rw [S.ordinary.zero_iff,← S.sector.projection S.number,
    sq_eq_zero_iff,norm_eq_zero,sub_eq_zero,eq_comm (a := S.u),Submodule.starProjection_eq_self_iff]

variable [FiniteDimensional ℝ E]

/-- Trace data are needed only where the ordinary point pins are distinct. -/
structure Electrons (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (K R ℓ : ℝ)
    (m : ℕ) (f p : (Fin m → X) → ℝ) where
  E : Type
  Y : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  [out : NormedAddCommGroup Y]
  [outSpace : NormedSpace ℝ Y]
  D : (Fin m → X) → E →ₗ[ℝ] Y
  bundle : Bundle μ d N K R ℓ D
  large : 2 ≤ N
  flux : 2*m ≤ Chart.flux N m
  readout : ∀ A, Positive (matrix d A) → Nonempty (Slice μ d N A (D A) (f A) (p A))

attribute [local instance] Electrons.normed Electrons.inner Electrons.finite
  Electrons.out Electrons.outSpace

theorem Electrons.away {f p} (B : Electrons μ d N K R ℓ m f p)
    (he : 0 < ε) (he' : ε ≤ 1) (ha : Apart d (ε*ℓ) A) :
    f A ≤ (softCost m K R / ε^loss m) * p A := by
  let S := (B.readout A (ha.positive (mul_pos he B.bundle.positive))).some
  simp only [S.off,S.potential]
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos he _),mul_comm]
  exact sector_gap B.bundle B.large B.flux S.ordinary S.sector S.number he he' ha

end Laughlin.Jets

