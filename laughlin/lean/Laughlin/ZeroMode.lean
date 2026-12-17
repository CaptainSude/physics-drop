import Laughlin.ContactEnergy

/-! # Characterizing zero energy and the singular bosonic vector -/
noncomputable section
namespace Laughlin
open MeasureTheory Filter Set Motion Weighted Tracer Forms
open scoped Topology RealInnerProductSpace

theorem Forms.Form.fixed {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : Form H α) {a : α} (ha : P.good a) (hz : P.energy a = 0) :
    P.R (P.state a) = P.state a := by
  have h := P.stability (P.state a) (fun k ↦ P.test k a ha)
  rw [score,real_inner_self_eq_norm_sq,hz] at h
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_nonpos_iff _).mp
  linarith only [h,P.variational_bound (P.state a)]

theorem Weighted.Sobolev.Green.rigidity {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {m p : ℕ} {ρ : Y → Y → ℝ} {S : Sobolev ν m} (G : S.Green ρ p) {w : Y → ℝ}
    (hw : ∀ x, 0 < w x) {f} (hf : S.Domain w f) (hz : S.energy w f = 0) :
    f =ᵐ[ν] fun _ ↦ ∫ x, f x ∂ν := by
  have hg := (integral_eq_zero_iff_of_nonneg
    (fun x ↦ mul_nonneg (hw _).le (norms_nn _)) hf.grad).mp hz
  have hd : ∀ᵐ y ∂ν, S.d f y = 0 := by
    filter_upwards [hg] with y hy
    have he := (mul_eq_zero.mp hy).resolve_left (hw _).ne'
    funext i
    apply norm_eq_zero.mp
    apply (sq_nonpos_iff _).mp
    exact (Finset.single_le_sum (f := fun j ↦ ‖S.d f y j‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq he
  filter_upwards [G.value hf.regular] with x hx
  rw [hx.2]
  apply integral_congr_ae
  filter_upwards [hd] with y hy
  simp [Sobolev.expansion,hy]

namespace Contact
variable {X L : Type*} {d : X → X → ℝ} {n : ℕ}
  [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {M : Calculus μ d (n+1) L} {P : Charts M} (hn : n+1 < 6)
local notation "σ" => configMeasure μ (n+1)
local notation "W" => Weighted.limit d (n+1)
local notation "B" => shift (n+1)

omit [IsProbabilityMeasure μ] in
theorem Charts.d_one (P : Charts M) (h : M.smooth.test 1) :
    ∀ᵐ x ∂σ, M.S.d 1 x = 0 := by
  filter_upwards [P.reads _ h] with x hx
  funext i
  rw [(P.axes x i).sum (hx i)]
  simp [Axes.a,Axes.b]

omit [IsProbabilityMeasure μ] in
theorem Charts.one_energy (P : Charts M) (h : M.smooth.test 1) (w : Config X (n+1) → ℝ) :
    M.S.energy w 1 = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [P.d_one h] with x hx
  simp [hx,norms]

include hn in
theorem Charts.boson (P : Charts M) (h : M.smooth.test 1) :
    let Q := M.effective hn
    Q.good 1 ∧ Q.energy 1 = 0 ∧ Q.state 1 ≠ 0 ∧ Q.R (Q.state 1) = Q.state 1 ∧
      ∀ᵐ x ∂σ, M.ι (Q.state 1) x = (Real.sqrt (W x) : ℂ) := by
  dsimp only
  have H := limit_window M.geometry hn
  have hd := (M.core hn).1 1 h
  have he : (M.effective hn).energy 1 = 0 := P.one_energy h W
  refine ⟨hd,he,?_,(M.effective hn).fixed hd he,?_⟩
  · have hx := (M.model hn).state _ hd
    intro hz
    have hp : 0 < ‖vector σ W 1‖^2 := by
      rw [vector_sq H hd]
      simpa [Sobolev.mass] using positive_mass H.int H.positive
    simp [← hx,hz] at hp
  · rw [(M.model hn).state _ hd]
    filter_upwards [as_function H hd] with x hx
    simp [hx,liftFn]

include hn in
theorem Stokes.closed_bound (S : Stokes P) {z : Sobolev.Packed σ (n+1)}
    (hz : z ∈ closure (M.S.pack W '' {u | Off d M.smooth.test u})) :
    B * ‖Sobolev.first σ (n+1) z‖^2 ≤ ‖z‖^2 - ‖Sobolev.first σ (n+1) z‖^2 := by
  have hc := (Sobolev.first σ (n+1)).continuous.norm.pow 2
  refine closure_minimal ?_ (isClosed_le (continuous_const.mul hc)
    ((continuous_id.norm.pow 2).sub hc)) hz
  rintro _ ⟨u,hu,rfl⟩
  have H := limit_window M.geometry hn
  have hd := (M.core hn).1 _ hu.1
  change B * ‖Sobolev.first σ (n+1) (M.S.pack W u)‖^2 ≤
    ‖M.S.pack W u‖^2 - ‖Sobolev.first σ (n+1) (M.S.pack W u)‖^2
  rw [Sobolev.first_pack,Sobolev.packed_metric H hd,add_sub_cancel_left,vector_sq H hd]
  exact S.strict_bound hn hu

include hn in
theorem Stokes.excluded (S : Stokes P) (hm : 1 ≤ n) (h : M.smooth.test 1) :
    M.S.pack W 1 ∉ closure (M.S.pack W '' {u | Off d M.smooth.test u}) := by
  intro hz
  have hh := S.closed_bound hn hz
  have H := limit_window M.geometry hn
  have hd := (M.core hn).1 _ h
  rw [Sobolev.first_pack,Sobolev.packed_metric H hd,add_sub_cancel_left,vector_sq H hd,
    P.one_energy h] at hh
  have hx : 0 < B := by
    unfold shift
    have hh' : 0 < (n:ℝ) := by exact_mod_cast hm
    push_cast; rw [add_sub_cancel_right]; positivity
  apply (not_le_of_gt (mul_pos hx _)) hh
  simpa [Sobolev.mass] using positive_mass H.int H.positive

end Contact
end Laughlin
