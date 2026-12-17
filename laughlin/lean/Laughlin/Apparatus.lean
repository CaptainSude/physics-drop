import Laughlin.MotionTest
import Laughlin.Calibration

/-!
# Coherent electronics at one configuration

There are no tests among these data. The admissible tests are built
below from the coherent fields, their centers and their norms.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Finset Real Tracer
open scoped RealInnerProductSpace

variable {E α β I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ}
  {n m : ℕ} {A : Fin m → X} {K : ℝ}

structure Apparatus (E α β I : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
    (μ : Measure X) (d : X → X → ℝ) (A : Fin m → X) (n : ℕ) (K : ℝ) where
  large : 3 ≤ n
  count : m ≤ n+2
  sphere : SphereArea μ d
  M : Electronic E (Fin m) K
  free : Resolution α M.H M.Z
  pinned : Resolution β (M.energy univ) (M.survivors univ)
  sector : Sector (M.survivors univ) n m
  bulk : CoherentSystem free I μ d A (spinIndex n m) 0
  total : CoherentSystem pinned I μ d A (spinIndex n m) 1
  c : X → I
  b : X → I
  centerC : ∀ x, total.center (c x) = x
  centerB : ∀ x, total.center (b x) = x
  adj : ∀ x y z, ⟪total.f (c x) y,z⟫ = ⟪y,total.f (b x) z⟫
  car : ∀ x y, plus (total.f (c x)) (total.f (c y)) = 0
  cPin : ∀ i, total.f (c (A i)) = lower M i
  freeC : ∀ i, bulk.f (c (A i)) = lower M i
  freeB : ∀ i, bulk.f (b (A i)) = raise M i
  freeLocC : ∀ x, bulk.center (c x) = x
  freeLocB : ∀ x, bulk.center (b x) = x
  number : ∀ x y w, w ∈ sector.space → total.f (b x) (total.f (c y) w) ∈ sector.space
  number2 : ∀ x y w, w ∈ sector.space →
    total.f (b x) (total.f (b y) (total.f (c y) (total.f (c x) w))) ∈ sector.space
  imaginary : sector.iw = total.U.J sector.w
  pinTerm : ∀ i, total.term (.inr i) = total.f (b (A i)) * total.f (c (A i))
  same : ∀ x, total.term (.inl x) = bulk.term (.inl x)

namespace Apparatus
variable (P : Apparatus E α β I μ d A n K) {D : ℝ}

include P in
theorem count' : m ≤ n+3 := P.count.trans (by omega)

def fields := P.total.orbitals P.sphere (flux_range P.large P.count')

def lab (D : ℝ) : Lab E α β n m K where
  M := P.M
  free := P.free
  pinned := P.pinned
  sector := P.sector
  moving l u O W := D ≤ l ∧ 0 ≤ u ∧ Measurement P.fields l u
    O.toContinuousLinearMap W.toContinuousLinearMap
  pairs l O W z := D ≤ l ∧ Factorial P.fields P.sector.w l
    O.toContinuousLinearMap W.toContinuousLinearMap z ∧
    W P.sector.w ∈ P.sector.space ∧ ⟪P.sector.iw,W P.sector.w⟫ = 0
  hermitian _ _ _ _ h := h.2.2.right P.sector.w
  number _ _ _ _ h := h.2.2.1
  real_obs _ _ _ _ h := h.2.2.2

def model (sep : Apart (fun x y ↦ √n*d x y) D A) :
    SpinModel (P.lab D) I μ d A D where
  large := P.large
  count := P.count'
  sphere := P.sphere
  bulk := P.bulk
  allPins := P.total
  free i j hn := ⟨P.c (A i),P.b (A j),(P.freeC i).symm,(P.freeB j).symm,
    by rw [P.freeLocB,P.freeLocC]; exact sep j i hn.symm⟩
  pin _ _ _ _ h := h
  pair _ _ _ _ h := ⟨h.1,h.2.1⟩

abbrev down (x : X) := P.total.f (P.c x)
abbrev up (x : X) := P.total.f (P.b x)
def occupation (x : X) := P.up x * P.down x
def ordered (x y : X) := P.up x * P.up y * (P.down y * P.down x)

theorem resolve : hamiltonian P.pinned = hamiltonian P.free + ∑ i, P.occupation (A i) := by
  rw [P.total.resolution,P.bulk.resolution,one_smul,zero_smul,add_zero]
  simp only [P.same,P.pinTerm,occupation,up,down]

theorem pin_positive (x : X) (u : E) : 0 ≤ ⟪u,P.occupation x u⟫ := by
  rw [occupation,ContinuousLinearMap.mul_apply,← P.adj,real_inner_self_eq_norm_sq]
  positivity

theorem pin_zero (i) (x : E) (hx : x ∈ P.M.survivors univ) : P.occupation (A i) x = 0 := by
  have h : P.down (A i) x = 0 := by rw [down,P.cPin]; exact hx.2 i (mem_univ i)
  rw [occupation,ContinuousLinearMap.mul_apply,h,map_zero]

end Apparatus
end Laughlin.Transport
