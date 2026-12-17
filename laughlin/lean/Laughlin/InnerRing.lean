import Laughlin.Droplet

/-! # The inner angular momentum filter -/
noncomputable section
namespace Laughlin.Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}
open Tracer
variable {I X : Type*} {C r x N : ℝ} {O : Orbitals U I X C} {a : X}
  {f : ℕ → ℂ →ₗ[ℝ] Op E} {B : Op E}

theorem Polar.inside (h : Polar O a N q f) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hj : j ≤ q) (hr : √N*√x ≤ r) :
    ∃ F : ℕ → Op E, √(bin q x j) • f j 1 = Transport.average q F ∧
      ∀ t, ∃ i, F t = O.f i ∧ near O a r i := by
  refine ⟨fun t ↦ sample f q x (root q^t) ((root q^t)^j)⁻¹,(extract f hj x).symm,?_⟩
  intro t
  obtain ⟨i,hi,he⟩ := h _ hx (root q^t) ((root q^t)^j)⁻¹
    (by simp [norm_pow,root_norm]) (by simp [norm_pow,root_norm])
  exact ⟨i,hi,he.trans_le hr⟩

omit [FiniteDimensional ℝ E] in
theorem sample_zero (q : ℕ) (f : ℕ → ℂ →ₗ[ℝ] Op E) :
    sample f q 0 1 1 = f 0 1 := by
  rw [sample,sum_eq_single_of_mem 0 (by simp)]
  · simp [bin]
  intro i _ hn
  simp [bin,zero_pow hn]

theorem Polar.origin (h : Polar O a N q f) (hr : 0 ≤ r) :
    ∃ i, f 0 1 = O.f i ∧ near O a r i := by
  obtain ⟨i,hi,he⟩ := h 0 ⟨le_rfl,zero_le_one⟩ 1 1 (norm_one) (norm_one)
  rw [sample_zero] at hi
  rw [sqrt_zero,mul_zero] at he
  exact ⟨i,hi,he.trans_le hr⟩

def wrap (pair : Bool) (b c B : Op E) := if pair then b * B * c else B

omit [FiniteDimensional ℝ E] in
theorem wrap_average (pair : Bool) (b c : Op E) (q : ℕ) (f : ℕ → Op E) :
    wrap pair b c (Transport.average q f) =
      Transport.average q fun j ↦ wrap pair b c (f j) := by
  cases pair <;> simp [wrap,average_left,average_right]

omit [FiniteDimensional ℝ E] in
theorem wrap_scaled (pair : Bool) (b c B D : Op E) (t : ℝ) :
    wrap pair b c ((t • B)*(t • D)) = t^2 • wrap pair b c (B*D) := by
  cases pair <;> ext x <;> simp only [wrap,Bool.false_eq_true,↓reduceIte,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul,sq,smul_smul]

namespace Modes
variable (A : Modes O a N q)
def signal (pair : Bool) (j : ℕ) :=
  wrap pair (A.b 0 1) (A.c 0 1) (A.b j 1 * A.c j 1)

def pre (pair : Bool) (w : E) := if pair then A.c 0 1 w else w

theorem read (pair : Bool) {j : ℕ} (hj : j ≤ q) (v w : E) :
    ⟪v,A.signal pair j w⟫ = ⟪A.c j 1 (A.pre pair v),A.c j 1 (A.pre pair w)⟫ := by
  cases pair <;> simp only [signal,pre,wrap,Bool.false_eq_true,↓reduceIte,
    ContinuousLinearMap.mul_apply,A.adj j hj,A.adj 0 (Nat.zero_le _)]

theorem selfAdjoint (pair : Bool) (hj : j ≤ q) (s : ℝ) :
    Herm (s • A.signal pair j) := by
  intro v w
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    real_inner_smul_right,real_inner_smul_left,A.read pair hj, real_inner_comm w
      (A.signal pair j v),A.read pair hj,real_inner_comm]

end Modes
end Laughlin.Rim

namespace Laughlin.Rim.Modes
open Transport Real Finset

variable {E α I X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {C r x N : ℝ} {O : Orbitals U I X C} {a : X} {q j : ℕ}
  (A : Modes O a N q)

theorem localize (pair : Bool) (hx : x ∈ Set.Icc (0:ℝ) 1) (hj : j ≤ q)
    (hr : √N*√x ≤ r) : Blend O (near O a r) (bin q x j • A.signal pair j) := by
  have hr' : 0 ≤ r := (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)).trans hr
  obtain ⟨G,hG,ge⟩ := A.up.inside hx hj hr
  obtain ⟨H,hH,he⟩ := A.down.inside hx hj hr
  obtain ⟨o,u₀,ho⟩ := A.up.origin hr'
  obtain ⟨p,d₀,hp⟩ := A.down.origin hr'
  conv => arg 3; lhs; rw [← sq_sqrt (bin_nn hx q j)]
  rw [signal,← wrap_scaled,hG,hH,average_right,wrap_average]
  apply Blend.mean
  intro i _
  rw [average_left,wrap_average]
  apply Blend.mean
  intro l _
  obtain ⟨a,r₁,h₁⟩ := ge i
  obtain ⟨b,r₂,h₂⟩ := he l
  rw [r₁,r₂,u₀,d₀]
  apply Blend.single
  cases pair
  · exact Word.two h₁ h₂
  · simp only [wrap,↓reduceIte]
    rw [← mul_assoc,mul_assoc]
    exact Word.four ho h₁ h₂ hp

end Laughlin.Rim.Modes
