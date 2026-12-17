import Laughlin.FourierRing

/-! # Location of an angular momentum orbital in the propagation metric -/
noncomputable section
namespace Laughlin.Rim
open Transport Tracer
open MeasureTheory Real Resolution Finset
open scoped RealInnerProductSpace
variable {E α I X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {C d g : ℝ} {U : Flow S} {O : Orbitals U I X C} [MeasurableSpace Y] {ν : Measure Y}
  {A B : Op E} {w v : E}

variable {p : I → Prop} {a : X} {N r : ℝ} {q j : ℕ}

theorem mean_field {f : ℕ → Op E} {s : Finset ℕ} (hs : s.Nonempty) (u : ℝ)
    (h : ∀ t ∈ s, ∃ i, f t = O.f i ∧ remote O p d i) :
    Annulus O p d ((s.card:ℝ)*|u|) (∑ i ∈ s, u • f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    obtain ⟨l,hl,hn⟩ := h i (mem_singleton_self _)
    rw [sum_singleton,hl,card_singleton,Nat.cast_one,one_mul]
    exact Annulus.one _ _ hn
  | cons i s hi hs ih =>
    obtain ⟨l,hl,hn⟩ := h i (mem_cons_self ..)
    rw [sum_cons,hl,card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ |u|]
    exact Annulus.add (Annulus.one _ _ hn) (ih fun t ht ↦ h _ (mem_cons_of_mem ht))

def near (O : Orbitals U I X C) (a : X) (r : ℝ) (i : I) := O.d a (O.center i) ≤ r

/-- In a polar basis, a coherent field at squared chord x has the spin
coefficients in 'sample'. Units in the metric are √N times half-chord. -/
def Polar (O : Orbitals U I X C) (a : X) (N : ℝ) (q : ℕ)
    (f : ℕ → ℂ →ₗ[ℝ] Op E) := ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ z u : ℂ, ‖z‖ = 1 → ‖u‖ = 1 →
  ∃ i, sample f q x z u = O.f i ∧ O.d a (O.center i) = √N * √x

theorem Polar.orbital {f : ℕ → ℂ →ₗ[ℝ] Op E} (h : Polar O a N q f)
    (hs : ∀ x y, O.d x y = O.d y x) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hj : j ≤ q) (hr : d+r ≤ √N*√x) :
    Annulus O (near O a r) d 1 (√(bin q x j) • f j 1) := by
  rw [← extract f hj x]
  have he : ((range (q+1)).card : ℝ) * |((q:ℝ)+1)⁻¹| = 1 := by
    rw [card_range,Nat.cast_succ,abs_of_pos (by positivity),mul_inv_cancel₀ (by positivity)]
  conv => arg 4; rw [← he]
  refine mean_field (s := range (q+1)) (nonempty_range_iff.mpr (Nat.succ_ne_zero q))
    ((q:ℝ)+1)⁻¹ (f := fun t ↦ sample f q x (root q^t) ((root q^t)^j)⁻¹) ?_
  intro t _
  obtain ⟨i,hi,he'⟩ := h _ hx (root q^t) ((root q^t)^j)⁻¹
    (by simp [norm_pow,root_norm]) (by simp [norm_pow,root_norm])
  refine ⟨i,hi,?_⟩
  intro l hl
  change O.d a (O.center l) ≤ r at hl
  have ht := O.triangle a (O.center l) (O.center i)
  rw [he',hs _ a,hs (O.center l) (O.center i)] at ht
  linarith only [ht,hr,hl]

end Laughlin.Rim
