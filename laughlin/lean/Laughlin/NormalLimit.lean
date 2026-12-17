import Laughlin.PoissonTransform

/-!
# Convergence of the full analytic functions and every derivative

The input comparison for the occupations is only pointwise in j.
The factorial bound supplies local uniformity on the complex plane.
-/
noncomputable section
namespace Laughlin.Rim
open Finset Filter
open scoped Topology
variable {n m q j : ℕ} {pair : Bool}
  {ι : Type*} {l : Filter ι} {Q : ι → ℕ} {c : ι → ℕ → ℝ} {p : ℕ → ℝ}
  {z : ι → ℂ} {u : ℂ}

theorem entire_continuous (hp : ∀ j, p j ∈ Set.Icc (0:ℝ) 1) : Continuous (entire p) := by
  rw [continuous_iff_continuousAt]
  intro v
  apply tendsto_tsum_of_dominated_convergence
    (f := fun z j ↦ term (flat j)⁻¹ z (p j) j) (Real.summable_pow_div_factorial (‖v‖+1))
  · intro j
    exact (show Continuous (fun z ↦ term (flat j)⁻¹ z (p j) j) by unfold term; fun_prop).tendsto v
  filter_upwards [continuous_norm.continuousAt.eventually_le_const
    (show ‖v‖ < ‖v‖+1 by linarith)] with z hz
  exact fun j ↦ majorant (by unfold flat; positivity) le_rfl (hp j) hz

structure NormalLimit (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  each : ∀ n, Differentiable ℂ (F n)
  groups : TendstoLocallyUniformlyOn F f atTop Set.univ

namespace NormalLimit
variable {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (L : NormalLimit F f)
include L

theorem holomorphic : Differentiable ℂ f :=
  differentiableOn_univ.mp
    (L.groups.differentiableOn (Eventually.of_forall fun n ↦ (L.each n).differentiableOn)
      isOpen_univ)

theorem step : NormalLimit (fun n ↦ deriv (F n)) (deriv f) where
  each n z := ((L.each n).analyticAt z).deriv.differentiableAt
  groups := L.groups.deriv (Eventually.of_forall fun n ↦ (L.each n).differentiableOn) isOpen_univ

theorem all (j : ℕ) :
    NormalLimit (fun n ↦ iteratedDeriv j (F n)) (iteratedDeriv j f) := by
  induction j with
  | zero => simpa using L
  | succ j ih => simp only [iteratedDeriv_succ]; exact ih.step

theorem point (z : ℂ) : Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)) :=
  L.groups.tendsto_at (Set.mem_univ z)

theorem real_point (x : ℝ) :
    Tendsto (fun n ↦ (F n x).re) atTop (𝓝 (f x).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp (L.point x)

end NormalLimit

theorem rescale {Q : ℕ → ℕ} {c : ℕ → ℕ → ℝ} {a b : ℕ → ℝ} {A B : ℝ}
    (hQ : Tendsto Q atTop atTop)
    (hc : ∀ᶠ i in atTop, ∀ j ≤ Q i, c i j ∈ Set.Icc (0:ℝ) 1)
    (hp : ∀ j, Tendsto (fun i ↦ c i j) atTop (𝓝 (p j)))
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    NormalLimit (fun i z ↦ (a i:ℂ) * weighted (Q i) (c i) (b i*z))
      (fun z ↦ (A:ℂ) * poisson p (B*z)) := by
  have hv : ∀ j, p j ∈ Set.Icc (0:ℝ) 1 := by
    intro j
    apply isClosed_Icc.mem_of_tendsto (hp j)
    filter_upwards [hc,hQ.eventually (eventually_ge_atTop j)] with i hi hj
    exact hi _ hj
  have hcont := entire_continuous hv
  refine ⟨fun i ↦ ?_,?_⟩
  · unfold weighted term
    fun_prop
  have hm : Continuous (fun z ↦ (A:ℂ)*poisson p ((B:ℂ)*z)) := by
    unfold poisson; fun_prop
  rw [tendstoLocallyUniformlyOn_univ,tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  let l : Filter (ℕ × ℂ) := atTop ×ˢ 𝓝 x
  have h₁ : Tendsto Prod.fst l atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
  have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hb.comp h₁)).mul h₂
  have hw := weighted_limit (hQ.comp h₁) (c := c ∘ Prod.fst) (p := p) (h₁.eventually hc)
    (fun j ↦ (hp j).comp h₁) ht
  exact (((hm.tendsto x).comp h₂).prodMk_nhds
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp (ha.comp h₁)).mul hw)).mono_right
      (nhds_le_uniformity _)

end Laughlin.Rim
