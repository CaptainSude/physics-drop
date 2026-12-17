import Laughlin.Apparatus

/-!
# Coherent evaluation and the two factorial marginals

The spinor chart can be chosen separately for each pair of points to
avoid evaluating at its pole. The value of the overall normalization
is eliminated using the same integral with no fixed electron.
-/
noncomputable section
namespace Laughlin.Transport
open Chart MeasureTheory Complex Tracer Tracer.Plasma
open scoped RealInnerProductSpace

def multiplicityOne (n m : ℕ) := (flux n m:ℝ)+1
def factor (n m : ℕ) := multiplicityOne n m/n

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}

def density (a : Config m) (x : Config n) :=
  normSq (wave a x) / metricProd x (flux n m)

theorem density_integral [IsProbabilityMeasure μ] (C : Affine μ d) (a : Config m) (n : ℕ) :
    (∫ x, density a (C.coord ∘ x) ∂configMeasure μ n) =
      metricProd a n * Z μ d n (C.point ∘ a) := by
  rw [Z,← integral_const_mul]
  apply integral_congr_ae
  have he : ∀ᵐ x ∂configMeasure μ n, ∀ i, C.point (C.coord (x i)) = x i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae C.ae
  filter_upwards [he] with x hx
  rw [density,C.wave_norm,show C.point ∘ C.coord ∘ x = x from funext hx]

omit [MeasurableSpace X] in
theorem comp_cons {Y : Type*} (f : X → Y) (x : X) (a : Fin n → X) :
    f ∘ (Fin.cons x a) = (Fin.cons (f x) (f ∘ a) : Fin (n+1) → Y) := by
  funext i
  cases i using Fin.cases <;> simp

theorem slice_one [IsProbabilityMeasure μ] (C : Affine μ d) (a : Config m) (n : ℕ) (x : ℂ) :
    (∫ y, density a (Fin.cons x (C.coord ∘ y)) ∂configMeasure μ n) =
      metricProd a (n+1) * marginalize μ (kernel d (C.point ∘ a) (N := n+1)) (C.point x) := by
  rw [marginalize,← integral_const_mul]
  apply integral_congr_ae
  have he : ∀ᵐ y ∂configMeasure μ n, ∀ i, C.point (C.coord (y i)) = y i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae C.ae
  filter_upwards [he] with y hy
  rw [density,C.wave_norm,comp_cons,show C.point ∘ C.coord ∘ y = y from funext hy]

theorem slice_two [IsProbabilityMeasure μ] (C : Affine μ d) (a : Config m) (n : ℕ) (x z : ℂ) :
    (∫ y, density a (Fin.cons x (Fin.cons z (C.coord ∘ y))) ∂configMeasure μ n) =
      metricProd a (n+2) *
      marginalize μ (conditioned d (C.point ∘ a) (C.point x) (n := n+1)) (C.point z) := by
  rw [marginalize,← integral_const_mul]
  apply integral_congr_ae
  have he : ∀ᵐ y ∂configMeasure μ n, ∀ i, C.point (C.coord (y i)) = y i :=
    ae_all_iff.mpr fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).quasiMeasurePreserving.ae C.ae
  filter_upwards [he] with y hy
  rw [density,C.wave_norm,comp_cons,comp_cons,show C.point ∘ C.coord ∘ y = y from funext hy]
  rfl

variable {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  {A : Fin m → X} {K : ℝ}

/-- The L² formulas for evaluation on a normalized exterior power.
The factor q+1 comes from the reproducing vector. The factor n(n−1)
is due to two successive contractions. -/
def Evaluation (P : Apparatus E α β I μ d A (n+2) K) :=
  ∀ x z, ∃ (C : Affine μ d) (a : Config m) (b e : ℂ) (c : ℝ),
    C.point ∘ a = A ∧ C.point b = x ∧ C.point e = z ∧
    c * (∫ y, density a (C.coord ∘ y) ∂configMeasure μ (n+2)) = 1 ∧
    multiplicityOne (n+2) m * ‖P.down x P.sector.w‖^2 =
      (n+2:ℕ) * c * (∫ y, density a (Fin.cons b (C.coord ∘ y)) ∂configMeasure μ (n+1)) ∧
    multiplicityOne (n+2) m ^ 2 * ‖P.down z (P.down x P.sector.w)‖^2 =
      (n+2:ℕ) * ((n+1:ℕ):ℝ) * c *
      (∫ y, density a (Fin.cons b (Fin.cons e (C.coord ∘ y))) ∂configMeasure μ n)

end Laughlin.Transport
