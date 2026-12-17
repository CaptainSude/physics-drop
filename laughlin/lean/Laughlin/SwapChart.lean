import Laughlin.SwapWindow

/-! # A reference window from the spherical model -/
noncomputable section
namespace Laughlin.Swap
open MeasureTheory Real Finset Filter
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {a b c d r s t u v K M ε δ : ℝ} {n m j k : ℕ}
  {f g h : Ω → ℝ} {F G : Ω × Ω → ℝ}
  {L R : Ω → Ω → Prop}

open Bulk
variable {C g η : ℝ}

def Pairs (C g η d M : ℝ) (μ : Measure Ω) (n : ℕ) (L R : Ω → Ω → Prop) :=
  ∀ f g', Test L 1 f → Test R 1 g' → Nonempty (PairZoom C g η d M n
    (∫ x, f x ∂μ) (∫ x, g' x ∂μ) (∫ x, f x*g' x ∂μ))

def Views (C g η : ℝ) (μ ν : Measure Ω) (n m : ℕ) (L : Ω → Ω → Prop) :=
  ∀ f, Test L 1 f → Nonempty (Zoom C g η n m (∫ x, f x ∂μ) (∫ x, f x ∂ν))

/-- These data relate ordinary configuration integrals to readouts in
large spheres. They require no decay of correlations or agreement
between the planar measures. -/
structure Charts (C g η d M : ℝ) (μ ν : Measure Ω) (n m : ℕ)
    (L R : Ω → Ω → Prop) : Prop where
  inside : ∀ x, L x x
  outside : ∀ x, R x x
  left : Pairs C g η d M μ n L R
  right : Pairs C g η d M ν m L R
  views : Views C g η μ ν n m L

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem Charts.window (h : Charts C g η d M μ ν n m L R)
    (hc : 1 ≤ C) (hg : 0 < g) (hs : 0 < η) (hm : 1 ≤ M)
    (hd : 0 ≤ d) (hn : 1 ≤ n) (hi : 1 ≤ m) (hn' : d ≤ √n) (hi' : d ≤ √m) :
    Window μ ν L R (allowance C g η M d) := by
  refine ⟨h.inside,h.outside,agrees_of_unit ?_,mix_of_unit ?_,mix_of_unit ?_⟩
  · intro f hf
    obtain ⟨Z⟩ := h.views f hf
    exact Z.bound hc hg hs hm hd hn hi hn' hi'
  · intro f g' hf hg'
    obtain ⟨Z⟩ := h.left f g' hf hg'
    exact Z.bound hc hg hs hm hd hn hn'
  intro f g' hf hg'
  obtain ⟨Z⟩ := h.right f g' hf hg'
  exact Z.bound hc hg hs hm hd hi hi'

end Laughlin.Swap

