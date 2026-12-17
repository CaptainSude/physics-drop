import Laughlin.JetAtlas
import Laughlin.Apparatus
import Laughlin.MagneticLength

/-! # Separated reference gap, restricted to the pin kernel -/
noncomputable section
open Finset MeasureTheory Real
namespace Laughlin.Jets
open Tracer Transport

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : ℝ} {D : E →ₗ[ℝ] Y} {m N : ℕ}

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {R ℓ : ℝ} {T : (Fin m → X) → E →ₗ[ℝ] Y} {A : Fin m → X}

/-- The restricted Fock space is the joint kernel of the coherent
annihilators. Its pair energy is the restriction of the unpinned one.
Locality comes from the same coherent model as in the exchange proof. -/
structure Reference (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (K : ℝ) (A : Fin m → X)
    (D : E →ₗ[ℝ] Y) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℝ H]
  [finite : FiniteDimensional ℝ H]
  α : Type
  β : Type
  I : Type
  [fin : Fintype α]
  [zero : Zero α]
  [fin' : Fintype β]
  [zero' : Zero β]
  P : Apparatus H α β I μ d A N K
  J : E →ₗᵢ[ℝ] H
  restrict : ∀ x, P.M.H (J x) = ‖D x‖^2
  vanish : ∀ i x, P.M.C i (J x) = 0
  full : ∀ y, (∀ i, P.M.C i y = 0) → ∃ x, J x = y

attribute [local instance] Reference.normed Reference.inner Reference.finite Reference.fin
  Reference.zero Reference.fin' Reference.zero'

def start (K : ℝ) (m : ℕ) := 5 * Electronic.cost K m

theorem start_ge (hk : 1 ≤ K) (m) : 1 ≤ start K m := by
  unfold start
  linarith [Electronic.cost_one (m := m) hk]

theorem Reference.gap [IsProbabilityMeasure μ] (P : Reference μ d N K A D)
    (U : Sphere.Units N ℓ) (h : active K 1 m R) (ha : Apart d (R*ℓ) A) :
    Lower D (start K m) := by
  have hs : Apart (fun x y ↦ √N * d x y) (1*R) A := by
    intro i j hij
    change 1*R ≤ √N * d (A i) (A j)
    rw [one_mul,← U.scaled,le_div_iff₀ U.pos]
    exact ha i j hij
  have hm' : P.P.M.Mixed univ (Electronic.tolerance K (univ : Finset (Fin m)).card) :=
    ((P.P.model hs).estimate (A := 8) P.P.M.one_le h).mixed'
  intro x
  let F := P.P.M.survivors univ
  have hy : F.starProjection (P.J x) ∈ P.P.M.survivors univ := F.starProjection_apply_mem _
  obtain ⟨w,hw⟩ := P.full _ (fun i ↦ hy.2 i (mem_univ _))
  have h₀ : D w = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← P.restrict,hw]
    exact P.P.M.zero _ hy.1
  apply (defect_le (LinearMap.mem_ker.mpr h₀) x).trans
  rw [← P.J.norm_map (x-w),map_sub,hw]
  have h₁ : 0 ≤ start K m := zero_le_one.trans (start_ge P.P.M.one_le m)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h₁ (norm_nonneg _))).mp
  have he := P.P.M.gap hm' (P.J x)
  rw [card_fin,Electronic.energy,P.restrict,sum_eq_zero
    (fun i _ ↦ by rw [P.vanish,norm_zero]; norm_num),add_zero] at he
  exact he.trans (le_of_eq (by unfold start; ring))

/-- A bound independent of N and of all coordinates, including collisions. -/
def uniformCost (m : ℕ) (K R : ℝ) := steps (extent m R) (start K m) m

theorem uniform_ge (m R) (hk : 1 ≤ K) : 1 ≤ uniformCost m K R :=
  (start_ge hk m).trans (steps_ge (zero_le_one.trans (start_ge hk m)) ..)

structure Bundle (μ : Measure X) (d : X → X → ℝ) (N : ℕ) (K R ℓ : ℝ)
    (T : (Fin m → X) → E →ₗ[ℝ] Y) : Prop where
  atlas : Nonempty (Atlas μ d N T)
  positive : 0 < ℓ
  magnetic : (N:ℝ)*ℓ^2 = 1
  onset : 0 < R
  room : spanFactor (m+1)*(R*ℓ) ≤ 1/2
  single : 1 ≤ K
  probability : IsProbabilityMeasure μ
  ready : active K 1 m R
  far : ∀ A, Apart d (R*ℓ) A → Nonempty (Reference μ d N K A (T A))

attribute [local instance] Atlas.meas

omit [FiniteDimensional ℝ E] in
theorem Bundle.geometry (B : Bundle μ d N K R ℓ T) : SphereArea μ d := B.atlas.some.B.area

theorem Bundle.gap (B : Bundle μ d N K R ℓ T) (A) : Lower (T A) (uniformCost m K R) := by
  letI := B.probability
  obtain ⟨M⟩ := B.atlas
  exact compressed M.B.area M.B.meridians M.charts B.positive B.magnetic B.onset B.room
    (zero_le_one.trans (start_ge B.single m))
      (fun x hx ↦ (B.far x hx).some.gap ⟨B.positive,B.magnetic⟩ B.ready hx) A

end Laughlin.Jets

