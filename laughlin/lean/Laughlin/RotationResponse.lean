import Laughlin.Turn

/-! # Derivatives of the actual marginals along rotations -/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Filter Set
open scoped RealInnerProductSpace Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}
variable [IsProbabilityMeasure μ] {P : Apparatus E α β I μ d A (n+2) K}
  {o : ℝ → Spot X} {t D r : ℝ} {s : Scale} (T : Turn P o t) (h : Evaluation P)

def traceAlong (μ : Measure X) (d : X → X → ℝ) (A : Fin m → X) (n : ℕ) (o : ℝ → Spot X) :=
  fun u ↦ readout μ d A n (o u)

def Turn.test (h : Evaluation P) (hc : T.clear s D r) :
    (P.lab D).MotionTest s r (traceAlong μ d A n o) t where
  H := hamiltonian P.free
  pin i u := P.occupation (T.pin i u)
  W i := (T.lift i).W
  w u := T.Y u P.sector.w
  O := P.observe (o t)
  observable := P.observable D _
  initial := T.initial _
  origin := by simp only [T.anchor]; exact P.resolve.symm
  regular := T.smooth _
  unit := Eventually.of_forall fun u ↦ ((T.Y u).norm_map _).trans P.sector.unit
  ground := T.ground
  measure := by
    filter_upwards [T.frame] with u hu
    rw [traceAlong,h.measured,← hu,(T.Y u).inner_map_map]
  pins i := (T.lift i).germ (T.anchor i)
  support i := by
    rcases hc i with hv|⟨l,hl,hd,hr,hv,hz⟩
    · exact Or.inl ((T.lift i).still hv)
    exact Or.inr ⟨l,_,hl,hr,hv,hd,mul_nonneg (sqrt_nonneg _) (T.lift i).speed,T.labTest hz⟩

variable (hg : P.pinned.band (Electronic.threshold K m))
include h hg

theorem Turn.measured (hc : T.clear s D r) :
    HasDerivAt (traceAlong μ d A n o) (deriv (traceAlong μ d A n o) t) t ∧
    Driven (P.lab D).tests s m r (deriv (traceAlong μ d A n o) t) :=
  (T.test h hc).measured hg

theorem Evaluation.arc (ht : ∀ u ∈ Icc (0:ℝ) 1, ∃ T : Turn P o u, T.clear s D r) :
    Arc (P.lab D).tests s m r (readout μ d A n (o 0)) (readout μ d A n (o 1)) := by
  refine ⟨traceAlong μ d A n o,deriv (traceAlong μ d A n o),rfl,rfl,?_⟩
  intro u hu
  obtain ⟨Q,hq⟩ := ht u hu
  exact Q.measured h hg hq

end Laughlin.Transport
