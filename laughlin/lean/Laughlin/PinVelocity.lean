import Laughlin.Readout

/-!
# A coherent pin in motion

In a horizontal phase convention the derivative of the coherent orbital
at flux q is √q times the spinor speed times the first excited orbital.
Only the phase-independent product represents the pin.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Filter
open scoped RealInnerProductSpace Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}

structure Lift (P : Apparatus E α β I μ d A n K) (x : ℝ → X) (t v : ℝ) where
  b : ℝ → Op E
  c : ℝ → Op E
  j : I
  k : I
  position : ∀ᶠ u in 𝓝 t, b u * c u = P.occupation (x u)
  initialB : b t = P.up (x t)
  initialC : c t = P.down (x t)
  locB : P.total.center j = x t
  locC : P.total.center k = x t
  speed : 0 ≤ v
  raise : HasDerivAt b ((√(Chart.flux n m)*v) • P.total.f j) t
  lower : HasDerivAt c ((√(Chart.flux n m)*v) • P.total.f k) t

namespace Lift
variable {P : Apparatus E α β I μ d A n K} {x : ℝ → X} {t v : ℝ} (L : Lift P x t v)

def W := (√(Chart.flux n m)*v) • (P.total.f L.j * P.down (x t)) +
  (√(Chart.flux n m)*v) • (P.up (x t) * P.total.f L.k)

theorem diff : HasDerivAt (fun u ↦ P.occupation (x u)) L.W t := by
  have h := L.raise.mul L.lower
  rw [L.initialB,L.initialC] at h
  apply HasDerivAt.congr_of_eventuallyEq _ (show _ =ᶠ[𝓝 t] (L.b * L.c) from L.position.mono fun _ hh ↦ hh.symm)
  apply h.congr_deriv
  ext a
  simp only [W,ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,map_smul]

theorem germ {i : Fin m} (hi : x t = A i) :
    PinGerm (P.M.survivors Finset.univ) (fun u ↦ P.occupation (x u)) L.W t := by
  refine ⟨fun u ↦ P.pin_positive _,?_,?_,L.diff⟩
  · intro u a b
    rw [real_inner_comm b (P.occupation (x u) a),P.occupation_form,P.occupation_form,
      real_inner_comm]
  · intro a ha
    rw [hi]; exact P.pin_zero i a ha

theorem herm {i : Fin m} (hi : x t = A i) : Herm L.W :=
  fun a b ↦ ((L.germ hi).symm a b).trans (real_inner_comm ..)

theorem still (hv : v = 0) : L.W = 0 := by simp only [W,hv,mul_zero,zero_smul,add_zero]

include L in
theorem cost : |√(Chart.flux n m)*v|+|√(Chart.flux n m)*v| ≤ common m * (√n*v) := by
  have hf : (Chart.flux n m:ℝ) ≤ 4*n := by
    have ha := P.count
    have hb := P.large
    exact_mod_cast (show Chart.flux n m ≤ 4*n by unfold Chart.flux; omega)
  have ht := Real.sqrt_le_sqrt hf
  rw [Real.sqrt_mul (by norm_num),show √(4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at ht
  have hv := L.speed
  rw [abs_of_nonneg (by positivity)]
  have ho := mul_le_mul_of_nonneg_right ht hv
  have hc : 4 ≤ common m := by linarith only [common_area m,Nat.cast_nonneg (α := ℝ) m]
  linarith only [ho,mul_le_mul_of_nonneg_right hc (show 0 ≤ √n*v by positivity)]

end Lift
end Laughlin.Transport
