import Laughlin.Parity

/-! # Constructing the angular components in a Fock sector -/
noncomputable section
namespace Laughlin.Split
open Rim
open Transport MeasureTheory Real Chart Finset
open scoped RealInnerProductSpace

variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {μ : Measure ℂ} {n m q j : ℕ}

variable {k i l : ℕ} {s t : ℝ} {D : Band U μ q 2 n} {B M : Op E}
  {b c : ℕ → Op E} {x : ℕ → E}

theorem square_root (s : ℝ) : ∃ z : ℂ, z^2 = s := by
  rcases le_total 0 s with h|h
  · exact ⟨√s,by rw [← Complex.ofReal_pow,sq_sqrt h]⟩
  refine ⟨Complex.I * √(-s),?_⟩
  rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,sq_sqrt (by linarith)]
  simp

/-- The carrier contains the standard Laughlin sections. The
unpinned V₁ kernel is read off by the cubic-zero criterion. -/
structure Bare (D : Band U μ q 2 n) (B : Op E) : Prop where
  physical : ∀ a : Config 2, ∃ v ∈ D.space, D.eval v = wave a
  zero : ∀ v ∈ D.space, B v = 0 ↔ Extra (0 : Config 0) q (D.eval v)

/-- Normalization is at the common origin before splitting. -/
structure Components (D : Band U μ q 2 n) (B : Op E) (t : ℝ) (x : ℕ → E) : Prop where
  mem : ∀ k, x k ∈ D.space
  bare : ∀ k, B (x k) = 0
  read : ∀ k z, D.R • D.eval (x k) z = t^k • part k z

theorem bulk_wave (a : Config 2) (hq : flux n 2 ≤ q) :
    Extra (0 : Config 0) q (n := n) (wave a) := by
  intro z i
  obtain ⟨P,hp,he⟩ := wave_admissible a z i
  exact ⟨P,hp.1.trans hq,hp.2.1,by simp [holes],he⟩

theorem Bare.components (h : Bare D B) (hq : flux n 2 ≤ q) (t : ℝ) :
    ∃ x, Components D B t x := by
  have hw (s : ℝ) : ∃ v ∈ D.space, B v = 0 ∧ ∀ z, D.eval v z =
      ∑ k ∈ range (n+1), s^k • (t^k • part k z) := by
    obtain ⟨w,hw⟩ := square_root (s*t)
    obtain ⟨v,hv,he⟩ := h.physical ![w,-w]
    refine ⟨v,hv,(h.zero _ hv).mpr (by rw [he]; exact bulk_wave _ hq),fun z ↦ ?_⟩
    rw [he,Split.physical,hw,split_sum]
    simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,mul_pow,mul_assoc]
  choose V hV h₁ h₂ using hw
  have hm k : pick n k V ∈ D.space := D.space.sum_mem fun i _ ↦ D.space.smul_mem _ (hV i)
  have hc k : B (pick n k V) = 0 := by simp [pick,map_sum,h₁]
  refine ⟨fun k ↦ if k ≤ n then D.R⁻¹ • pick n k V else 0,?_,?_,?_⟩
  · intro k
    split
    · exact D.space.smul_mem _ (hm _)
    exact D.space.zero_mem
  · intro k
    split <;> simp [hc]
  intro k z
  split
  · next hk =>
    rw [map_smul,Pi.smul_apply,smul_inv_smul₀ D.pos.ne']
    have he := pick_sum (fun j ↦ t^j • part j z) hk
    simpa only [pick,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,h₂] using he
  next hk => simp [past (lt_of_not_ge hk)]

end Laughlin.Split
