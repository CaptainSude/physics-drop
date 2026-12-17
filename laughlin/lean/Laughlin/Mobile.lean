import Laughlin.ScalarSphere

/-!
# From the microscopic data to the effective resolvent

No assumption of existence, closedness, compactness, convergence or
variational characterization is made on any scalar operator here.
The only resolvents supplied are those of the full microscopic systems.
-/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Filter Weighted Tracer Forms Real
open scoped Topology

variable {X L : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {H : ℕ → Type*} {α : ℕ → Type*} {n : ℕ} {N : ℕ → ℕ} {g : ℕ → ℝ}
  [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  {K R : ℝ} {P : ∀ k, Form (H k) (α k)}
  {J : ∀ k, Identification L (H k)}

namespace Calculus
variable (A : Calculus μ d (n+1) L) (F : Plasma.Family μ d N (n+1))

def embed (k : ℕ) := (A.sector (F.W k) (Plasma.symmetry _ _ _)).state

/-- On the smooth full core split into projected and perpendicular fields.
The projected part on a smooth scalar coefficient is itself a core test.
No energy equality with the scalar form is required in either direction. -/
structure AtSize (k : ℕ) (K R g : ℝ) (P : Form (H k) (α k)) (J : Identification L (H k)) : Prop where
  pure : ∀ f, A.smooth.test f →
    ∃ a, P.good a ∧ P.state a = J.up (A.embed F k f) ∧
    ∃ U, ∃ T : Trial μ d (N k) (exp (-F.L k)) K R g (F.W k) 0 U (P.energy a),
      T.Aligned (A.S.d f) ∧ T.Pure
  decompose : ∀ a, P.good a →
    ∃ f, A.smooth.test f ∧ J.down (P.state a) = A.embed F k f ∧
    ∃ U, ∃ T : Trial μ d (N k) (exp (-F.L k)) K R g (F.W k)
      (‖P.state a - J.up (A.embed F k f)‖^2) U (P.energy a), T.Aligned (A.S.d f)

theorem mobile (hm : 2 ≤ n+1) (hn : n+1 < 6) (hg : ∀ k, 0 < g k)
    (h : Tendsto (fun k ↦ g k / (N k:ℝ)) atTop atTop)
    (e : ∀ k, A.AtSize F k K R (g k) (P k) (J k)) :
    IsCompact (closure ((A.effective hn).R '' Metric.closedBall 0 1)) ∧
    Tendsto (fun k ↦ ‖(P k).R - (J k).push (A.effective hn).R‖) atTop (𝓝 0) := by
  have B := from_magnetic A.geometry hn F.magnetic F.measurable
  have B' := fun k ↦ Sobolev.self_window (B.terms k)
  let T := fun k ↦ A.sector (F.W k) (Plasma.symmetry _ _ _)
  have C := fun k ↦ A.smooth.core A.rules B.space (B' k)
  let Q := fun k ↦ (T k).restricted (B' k) B.space A.green A.rellich A.rules (C k)
  have hQ : ∀ k, Model A.S (F.W k) A.ι (Q k) := fun k ↦
    (T k).restricted_model (B' k) B.space A.green A.rellich A.rules (C k)
  exact ⟨A.compact hn,norm_resolvent F hm hn hg h A.green A.rellich hQ (A.model hn)
    (fun k ↦ ⟨(e k).pure,(e k).decompose⟩)⟩

end Calculus
end Laughlin.Motion
