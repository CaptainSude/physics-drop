import Laughlin.EvenTransform

/-! # Local uniform convergence of the holomorphic norm polynomials -/
noncomputable section
namespace Laughlin.Split
open Rim Finset Real Chart Filter
open scoped Topology
variable {n k i j q N : ℕ} {s t R u : ℝ}
open MeasureTheory Transport
variable {C K r L : ℝ}
variable {z : ℂ} {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

theorem polynomial_real (n b) (s : ℝ) :
    polynomial n b s = (radial n b s : ℂ) := by
  simp [polynomial,monomial,radial]

def curves (a : ℕ → ℕ → ℝ) (n) := radial n (a n)
def extensions (a : ℕ → ℕ → ℝ) (n) := polynomial n (a n)

namespace Approach
variable (A : Approach L a)
include A

theorem joint {ι : Type*} {l : Filter ι} {i : ι → ℕ} {w : ι → ℂ}
    (hi : Tendsto i l atTop) (hw : Tendsto w l (𝓝 z)) :
    Tendsto (fun x ↦ extensions a (i x) (w x)) l (𝓝 (functionG z)) := by
  let f := fun x k ↦ if k ≤ i x then monomial (a (i x)) (w x) k else 0
  have ht (k) : Tendsto (fun x ↦ f x k) l (𝓝 (monomial common z k)) := by
    apply ((Complex.continuous_ofReal.continuousAt.tendsto.comp ((A.point k).comp hi)).mul
      (hw.pow (2*k))).congr'
    filter_upwards [hi.eventually (eventually_ge_atTop k)] with x hx
    exact (if_pos hx).symm
  have hv : ∀ᶠ x in l, ∀ k, ‖f x k‖ ≤ major L (‖z‖+1) k := by
    filter_upwards [hi.eventually A.bound,hw.norm.eventually_le_const
      (show ‖z‖ < ‖z‖+1 by linarith)] with x hx he
    intro k
    unfold f
    split
    · exact dominates hx (A.pos ..) he
    rw [norm_zero,major]
    exact mul_nonneg (roof_pos _ _).le (by positivity)
  apply (tendsto_tsum_of_dominated_convergence (major_sum ..) ht hv).congr
  intro x
  rw [tsum_eq_sum (s := range (i x+1)) (fun k hk ↦
    if_neg (by rw [mem_range] at hk; omega : ¬ k ≤ i x))]
  exact sum_congr rfl fun k hk ↦ if_pos (Nat.le_of_lt_succ (mem_range.mp hk))

theorem normal (P : Bounds L) : NormalLimit (extensions a) functionG := by
  refine ⟨fun n ↦ ?_,?_⟩
  · unfold extensions polynomial monomial; fun_prop
  rw [tendstoLocallyUniformlyOn_univ,tendstoLocallyUniformly_iff_forall_tendsto]
  intro z
  let l : Filter (ℕ × ℂ) := atTop ×ˢ 𝓝 z
  have h₁ : Tendsto Prod.fst l atTop := tendsto_fst
  have h₂ : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  exact (((P.continuous.tendsto z).comp h₂).prodMk_nhds (A.joint h₁ h₂)).mono_right
    (nhds_le_uniformity _)

theorem real (P : Bounds L) (j) (s : Set ℝ) (hs : IsCompact s) :
    TendstoUniformlyOn (fun n ↦ iteratedDeriv j (curves a n))
      (iteratedDeriv j G) atTop s := by
  have he n : curves a n = Rim.realPart (extensions a n) := by
    funext x; rw [Rim.realPart,extensions,polynomial_real,Complex.ofReal_re]; rfl
  have D := A.normal P
  simp only [he,restrict_derivatives (D.each _),show G = Rim.realPart functionG from rfl,
    restrict_derivatives D.holomorphic]
  exact (D.all j).compact s hs

end Approach
end Laughlin.Split
