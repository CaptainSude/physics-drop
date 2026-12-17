import Laughlin.GuestMoment
import Laughlin.AxisComplete

/-!
# A continuous radial parameter for the density

No topology on the ambient sample space is needed.  Continuity is
checked on the distances themselves, including both endpoints.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Sphere Tracer Tracer.Plasma Tracer.Six
open scoped Topology ENNReal

variable {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {x y a : X} {n N m : ℕ} {q k t : ℝ}
open Set
variable [IsProbabilityMeasure ν] {s u : ℝ}

def clip (s : ℝ) := min 1 (max 0 s)
theorem clip_in (s) : clip s ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
theorem clip_eq (hs : s ∈ Icc (0:ℝ) 1) : clip s = s :=
  by rw [clip,max_eq_right hs.1,min_eq_right hs.2]

theorem representative (B : Axes μ d R) (a : X) (s : ℝ) :
    ∃ x, represents B a x (√(1-clip s)) (√(clip s)) := by
  apply B.full a
  rw [Complex.norm_of_nonneg (sqrt_nonneg _), Complex.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt (sub_nonneg.mpr (clip_in s).2),sq_sqrt (clip_in s).1,sub_add_cancel]

def along (B : Axes μ d R) (a : X) (s : ℝ) := (representative B a s).choose

theorem level (B : Axes μ d R) (a : X) (s : ℝ) :
    d a (along B a s) = √(clip s) :=
  (representative B a s).choose_spec.level.trans (Complex.norm_of_nonneg (sqrt_nonneg _))

theorem distance_cont (B : Axes μ d R) (a x : X) :
    Continuous (fun s ↦ d (along B a s) x) := by
  simp_rw [along,fun s ↦ (representative B a s).choose_spec.det x]
  unfold clip
  fun_prop

def radial (B : Axes μ d R) (k q : ℝ) (a : X) (n : ℕ) (s : ℝ) :=
  density μ d k q a n (along B a s)

def profile (B : Axes μ d R) (k q : ℝ) (a : X) (n : ℕ) (u : ℝ) :=
  radial B k q a n (u / ↑(n+1:ℕ))

omit [MeasurableSpace X] in
theorem cons_W (d : X → X → ℝ) (k q : ℝ) (a z : X) (x : Fin n → X) :
    W d k q a (Fin.cons z x) =
    (insertion d z x^3 * reservoir d x)^(k/3) * (d a z^2 * insertion d a x)^q := by
  rw [W,reservoir_cons]
  simp only [insertion,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem fixed_cont (B : Axes μ d R) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (x : Fin n → X) :
    Continuous (fun s ↦ W d k q a (Fin.cons (along B a s) x)) := by
  have hi : Continuous (fun s ↦ insertion d (along B a s) x) :=
    continuous_finset_prod _ fun i _ ↦ (distance_cont B a (x i)).pow 2
  have hd : Continuous (fun s ↦ d a (along B a s)) := by
    simp_rw [level B a]
    unfold clip
    fun_prop
  simp_rw [cons_W]
  exact (((hi.pow 3).mul continuous_const).rpow_const (fun _ ↦ Or.inr (by positivity))).mul
    (((hd.pow 2).mul continuous_const).rpow_const (fun _ ↦ Or.inr hq))

variable [IsProbabilityMeasure μ]

theorem radial_cont (B : Axes μ d R) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) :
    Continuous (radial B k q a n) := by
  unfold radial density marginalize
  refine Continuous.div_const ?_ _
  refine continuous_of_dominated (bound := fun _ ↦ 1) (fun s ↦ ?_) (fun s ↦ ?_)
    (integrable_const _) (Eventually.of_forall (fixed_cont B hk hq a))
  · exact ((measurable_W B.area k q a _).comp (meas_cons_fixed _)).aestronglyMeasurable
  exact Eventually.of_forall fun x ↦ contraction B.area hk hq a _

theorem continuous (B : Axes μ d R) (hk : 0 ≤ k) (hq : 0 ≤ q) (a : X) (n : ℕ) :
    Continuous (profile B k q a n) :=
  (radial_cont B hk hq a n).comp (continuous_id.div_const _)

end Laughlin.Guest
