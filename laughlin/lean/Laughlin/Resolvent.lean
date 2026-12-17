import Laughlin.ScalarLimit

/-! # The mobile tracer norm-resolvent theorem -/
noncomputable section
namespace Laughlin.Motion
open MeasureTheory Filter Forms Weighted Tracer Real
open scoped Topology

variable {X L : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {d : X → X → ℝ} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {H : ℕ → Type*} {α : ℕ → Type*} {n : ℕ} {N : ℕ → ℕ} {g : ℕ → ℝ}
  [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
  {K R : ℝ} {Q : ℕ → Form L (Config X (n+1) → ℂ)}
  {B : Form L (Config X (n+1) → ℂ)} {P : ∀ k, Form (H k) (α k)}
  {J : ∀ k, Identification L (H k)}
  {ι : L →ₗᵢ[ℝ] Lp ℂ 2 (configMeasure μ (n+1))}
  {S : Sobolev (configMeasure μ (n+1)) (n+1)}

/-- The full space and the electronic Hilbert space may change with k.
The scalar comparison is made in one fixed symmetry sector, identified
with a subspace of L² by ι. -/
theorem norm_resolvent (F : Plasma.Family μ d N (n+1)) (hm : 2 ≤ n+1) (hn : n+1 < 6)
    (hg : ∀ k, 0 < g k) (h : Tendsto (fun k ↦ g k / (N k:ℝ)) atTop atTop)
    (A : S.Green (Weighted.ρ d (n+1)) (2*(n+1))) (rel : S.Rellich)
    (q : ∀ k, Model S (F.W k) ι (Q k)) (b : Model S (Weighted.limit d (n+1)) ι B)
    (e : ∀ k, Split μ d (N k) (exp (-F.L k)) K R (g k) (F.W k) (P k) (Q k) (J k) S.d) :
    Tendsto (fun k ↦ ‖(P k).R - (J k).push B.R‖) atTop (𝓝 0) := by
  have h₁ := eliminate F (by omega) hg h e (fun k ↦ (q k).energy)
  have hw := from_magnetic (F.system 0).geo hn F.magnetic F.measurable
  have h₂ := scalar_limit A rel hw q b
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ h₃
  intro k
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((J k).push (Q k).R) _).trans
  rw [← (J k).push_sub]
  exact add_le_add le_rfl ((J k).push_bound _)

end Laughlin.Motion
