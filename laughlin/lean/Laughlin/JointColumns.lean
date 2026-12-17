import Laughlin.TensorRule

/-! # Simultaneous Parseval identity for all angular components -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter MeasureTheory Sphere
open scoped Topology ComplexConjugate
variable {n k i j q N : ℕ} {s t u : ℝ}
  {X : Type*} {Θ : Type} [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {z w : ℂ}
variable {c : ℝ} {wgt : ℕ → ℝ} {F : Index n → (Fin n → X) → ℂ}
  {e f : Index n}

def tags (n) : Finset (Σ _ : ℕ, Index n) :=
  (range (n+1)).sigma fun k ↦ (column n k).rows

theorem cap_tags (h : flux n 2 ≤ q) : ∀ b ∈ tags n, ∀ i, b.2 i ≤ q :=
  fun b hb i ↦ ((column n b.1).cap b.2 (mem_sigma.mp hb).2 i).trans h

theorem tags_unique (n) : Set.InjOn (fun b : Σ _ : ℕ, Index n ↦ b.2) (tags n) := by
  intro b hb c hc he
  obtain ⟨hb₁,hb₂⟩ := mem_sigma.mp hb
  obtain ⟨hc₁,hc₂⟩ := mem_sigma.mp hc
  have hi := mem_range.mp hb₁
  have hj := mem_range.mp hc₁
  change b.2 = c.2 at he
  have ht := (column n b.1).sum _ hb₂
  rw [he,(column n c.1).sum _ hc₂,level_two] at ht
  exact Sigma.ext (by omega) (heq_of_eq he)

def assembled (F : Index n → (Fin n → X) → ℂ) (w : ℂ) (x : Fin n → X) :=
  ∑ k ∈ range (n+1), w^k*∑ e ∈ (column n k).rows, (column n k).coeff e*F e x
def reference (F : Index n → (Fin n → X) → ℂ) (x : Fin n → X) :=
  ∑ e ∈ (table 2 n).rows, (table 2 n).coeff e * F e x

theorem Parseval.reference_mass (P : Parseval μ q c wgt F) (h : flux n 2 ≤ q) :
    (∫ x, ‖reference F x‖^2 ∂Tracer.configMeasure μ n) = c*denominator n wgt := by
  let T := table 2 n
  have ht : ∀ e ∈ T.rows, ∀ i, e i ≤ q :=
    fun e he i ↦ (T.cap e he i).trans h
  unfold reference
  refine (P.sum (b := id) ht (Set.injOn_id _) T.coeff).trans ?_
  rw [denominator,Table.sumWeight,mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm .. 

theorem Parseval.integral (P : Parseval μ q c wgt F) (h : flux n 2 ≤ q) (w) :
    (∫ x, ‖assembled F w x‖^2 ∂Tracer.configMeasure μ n) =
      c * ∑ k ∈ range (n+1), ‖w‖^(2*k)*score n k wgt := by
  let b := fun j : Σ _ : ℕ, Index n ↦ j.2
  let u := fun j : Σ _ : ℕ, Index n ↦ w^j.1*(column n j.1).coeff j.2
  have hv x : assembled F w x = ∑ j ∈ tags n, u j * F (b j) x := by
    simp only [assembled,tags,u,b,sum_sigma,mul_sum,mul_assoc]
  simp_rw [hv]
  refine (P.sum (b := b) (cap_tags h) (tags_unique n) u).trans ?_
  rw [tags,sum_sigma,mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [score,mul_sum,mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  simp only [u,b,norm_mul,norm_pow,mul_pow,← pow_mul,mul_comm k 2]
  ring

end Laughlin.Split
