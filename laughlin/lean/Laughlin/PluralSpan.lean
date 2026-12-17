import Laughlin.PluralExtend

/-! # Uniqueness and rank-one projection in an arbitrary spin frame -/
noncomputable section
namespace Laughlin.Occupied.Cut
open Finset Real
open Jets hiding sq
open scoped ComplexConjugate InnerProductSpace
variable {n q k m : ℕ} {i j : Fin n} {I : Occupation n}
open Transport.Orbital
variable {r s : Pair} {u v : Fin (q+1) → ℂ} {A : Fin m → Pair}
open Chart
variable {p : Config m} {w : Space (q+1)}
variable {y : Fin n → Pair} {C : Turn}

theorem rank_one (hw : w ∈ zero A q) (hn : ‖w‖ = 1) (n : ℕ)
    (h : ∀ v ∈ sector _ n, v ∈ zero A q → ∃ a : ℂ, v = a • w)
    (u : Space (q+1)) (hu : u ∈ sector _ n) :
    (zero A q).starProjection u = inner ℂ w u • w := by
  let F := zero A q
  obtain ⟨a,ha⟩ := h _ (number_projection A hu) (F.starProjection_apply_mem u)
  have he (x) (hx : x ∈ F) : inner ℝ x (F.starProjection u) = inner ℝ x u := by
    rw [← F.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hx]
  have hp : inner ℂ w (F.starProjection u) • w = inner ℂ w u • w := by
    rw [← complex_projection,← complex_projection,he _ hw,he _ (neutral hw Complex.I)]
  change F.starProjection u = _
  rw [← hp,ha,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
  simp

theorem turned_line (hq : 2 ≤ q) (hc : Moves C A (sites p)) (h : Line n q p)
    (hw : w ∈ sector _ n) (hz : w ∈ zero A q) (hn : ‖w‖ = 1)
    (u : Space (q+1)) (hu : u ∈ sector _ n) :
    (zero A q).starProjection u = inner ℂ w u • w := by
  obtain ⟨b,_,_,_,_,_,_,hb⟩ := h
  have he (x) (hx : x ∈ sector _ n) (h : x ∈ zero A q) :
      ∃ a : ℂ, C.Γ q x = a • b := by
    have hs := hb (C.Γ q x) (((C.power q).Y_sector _).mpr hx)
    rw [Submodule.starProjection_eq_self_iff.mpr (send_zero hq hc h)] at hs
    exact ⟨_,hs⟩
  obtain ⟨a,ha⟩ := he w hw hz
  have hne : a ≠ 0 := by
    intro e
    rw [e,zero_smul] at ha
    have ht := (C.Γ q).norm_map w
    rw [ha,norm_zero,hn] at ht
    exact zero_ne_one ht
  apply rank_one hz hn _ _ _ hu
  intro v hv hy
  obtain ⟨c,hc'⟩ := he v hv hy
  refine ⟨c/a,(C.Γ q).injective ?_⟩
  rw [map_smul,ha,hc',smul_smul,div_mul_cancel₀ _ hne]

end Laughlin.Occupied.Cut
