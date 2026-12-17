import Laughlin.SourceEstimate

/-! # A size-independent choice of accuracy and iteration length -/
noncomputable section
namespace Laughlin.Split
open Transport Real Finset
open scoped RealInnerProductSpace
variable {E α : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α]
  {H : E → ℝ} {F : Submodule ℝ E} {S : Resolution α H F}
  {U : Flow S} {r v g a : ℝ} {A B W : Op E} {w z : E}
variable {I X Y : Type*} {C d b : ℝ} {O : Orbitals U I X C} {p : I → Prop}
  [MeasurableSpace Y] {ν : MeasureTheory.Measure Y}
variable {k i j l : ℕ} {u D M ε : ℝ} {G : ℕ → Op E} {x y : ℕ → E}
open Filter
open scoped Topology

def cost (v M : ℝ) (i k : ℕ) := k/(2*v) * ((↑(i+1:ℕ):ℝ)*M)

def target (v g M : ℝ) (i k : ℕ) (δ : ℝ) :=
  cost v M i k * δ + Pole.θ v g ^ k * growth g M (i+1) ^ (i+1)

theorem parameters (hv : 0 < v) (hg : 0 < g) (hM : 0 ≤ M) (i : ℕ) (he : 0 < ε) :
    ∃ k δ, 0 < δ ∧ δ ≤ ε ∧ target v g M i k δ ≤ ε := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (Pole.theta_pos hv g).le (Pole.theta_small hv hg)
  have hl : Tendsto (fun k ↦ Pole.θ v g ^ k * growth g M (i+1) ^ (i+1))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using h.mul_const (growth g M (i+1) ^ (i+1))
  obtain ⟨k,hk⟩ := (hl.eventually (gt_mem_nhds (half_pos he))).exists
  have hi : 0 ≤ cost v M i k := by unfold cost; positivity
  let δ := min ε (ε/2/(1+cost v M i k))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨k,δ,hd,min_le_left _ _,?_⟩
  have ha := (le_div_iff₀ (show 0 < 1+cost v M i k by positivity)).mp
    (show δ ≤ _ from min_le_right _ _)
  unfold target
  linarith only [hd,ha,hk]

theorem Chain.next (h : Chain S G x) (hv : 0 < v) (hg : 0 < g)
    (gap : S.band g) {V : ℕ → Op E} (hM : 0 ≤ M)
    (hm : ∀ d, 1 ≤ d → d ≤ i+1 → ‖G d‖ ≤ M)
    (he : ∀ j ≤ i, ‖V j (x 0) - x j‖ ≤ ε) (k : ℕ) :
    ‖series U hv (source G i V) k (x 0) - x (i+1)‖ ≤ target v g M i k ε := by
  apply (inverse U hv hg gap (h.off i) h.start _ k).trans
  rw [target,cost,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.error hM hm he) (by positivity))
    (mul_le_mul_of_nonneg_left (h.bound hg gap hM hm le_rfl) (pow_nonneg (Pole.theta_pos hv g).le _))

end Laughlin.Split
