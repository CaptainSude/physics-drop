import Laughlin.Reference
import Laughlin.JetProjection

/-!
# Uniform full Fock gap for jet pinning

Compressing to sections with the required multiplicities costs only
a fixed multiple of the square root of the jet occupation. The constants
below depend on the number of labels and the separated data.
-/
noncomputable section
namespace Laughlin.Jets
open MeasureTheory Finset Real

variable {X E Y H Z : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {m N : ℕ} {T : E →ₗ[ℝ] Y} {K R ℓ : ℝ}

def releaseCost (m : ℕ) (L : ℝ) := 1 + L * (1 + 3 * √m)

theorem release_nn (m : ℕ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ releaseCost m L := by
  unfold releaseCost; positivity

/-- p keeps the allowed orbitals. J embeds their Fock space. In the
occupation basis Γ(p) is the diagonal projection onto the range of J. -/
structure Lift (μ : Measure X) (m : ℕ) (T : E →ₗ[ℝ] Y)
    (H Z : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  n : ℕ
  q : ℕ
  D : (Fin n → ℝ) → H →ₗ[ℝ] Z
  coherent : Coherent μ q D
  occ : Occupations n D
  p : Fin n → ℝ
  binary : Binary p
  rank : missing p univ = m
  J : E →ₗᵢ[ℝ] H
  include_eq : ∀ x, occ.gamma p (J x) = J x
  onto : ∀ u, ∃ x, J x = occ.gamma p u
  restriction : ∀ x, ‖T x‖ = ‖D 1 (J x)‖

namespace Lift
variable (L : Lift μ m T H Z)

def zeroSpace := (LinearMap.ker T).map L.J.toLinearMap
def jetEnergy (x) := ‖L.D 1 x‖^2 + L.occ.jet L.p x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
theorem jet_nn (x) : 0 ≤ L.occ.jet L.p x :=
  sum_nonneg fun I _ ↦ mul_nonneg (L.binary.count_nn I) (sq_nonneg _)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
theorem penalty_free (x) : L.occ.jet L.p (L.J x) = 0 := by
  apply sum_eq_zero
  intro I _
  by_cases h : ∀ i ∈ I, L.p i = 1
  · have : missing L.p I = 0 := sum_eq_zero fun i hi ↦ by rw [h i hi,sub_self]
    rw [this,zero_mul]
  push_neg at h
  obtain ⟨i,hi,hn⟩ := h
  have he : extWeight L.p I = 0 :=
    prod_eq_zero hi ((L.binary i).resolve_right hn)
  have hx := congrFun (congrArg L.occ.basis (L.include_eq x)) I
  rw [L.occ.gamma_basis,scaleOcc_apply,he] at hx
  rw [← hx]; simp

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ H] in
theorem kernel (x) : L.jetEnergy x = 0 ↔ x ∈ L.zeroSpace := by
  constructor
  · intro h
    have hu := L.occ.penalty L.binary x
    have hd : L.D 1 x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by unfold jetEnergy at h; linarith [L.jet_nn x]) (sq_nonneg _)))
    rw [jetEnergy,hd,norm_zero] at h
    have hx : x = L.occ.gamma L.p x :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (by linarith) (sq_nonneg _))))
    obtain ⟨w,hw⟩ := L.onto x
    rw [← hx] at hw
    refine Submodule.mem_map.mpr ⟨w,LinearMap.mem_ker.mpr ?_,hw⟩
    exact norm_eq_zero.mp (by rw [L.restriction,hw,hd,norm_zero])
  intro h
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp h
  change L.jetEnergy (L.J v) = 0
  rw [jetEnergy,L.penalty_free,← L.restriction,LinearMap.mem_ker.mp hv]
  simp

theorem bound (hk : 0 ≤ K) (h : Lower T K) (x) :
    defect L.zeroSpace x ^ 2 ≤ releaseCost m K ^ 2 * L.jetEnergy x := by
  let r := √(L.jetEnergy x)
  have he : 0 ≤ L.jetEnergy x := add_nonneg (sq_nonneg _) (L.jet_nn x)
  have hr : 0 ≤ r := sqrt_nonneg _
  obtain ⟨v,hv⟩ := L.onto x
  let w := (LinearMap.ker T).starProjection v
  have hw : L.J w ∈ L.zeroSpace :=
    Submodule.mem_map.mpr ⟨w,(LinearMap.ker T).starProjection_apply_mem v,rfl⟩
  have h₁ : ‖L.D 1 x‖ ≤ r := le_sqrt_of_sq_le (le_add_of_nonneg_right (L.jet_nn x))
  have h₂ : ‖x - L.occ.gamma L.p x‖ ≤ r :=
    le_sqrt_of_sq_le ((L.occ.penalty L.binary x).trans (le_add_of_nonneg_left (sq_nonneg _)))
  have h₃ := L.occ.release L.binary L.rank L.coherent x
  have h₄ : ‖T v‖ ≤ r + 3*√m*r := by
    rw [L.restriction,hv]
    exact h₃.trans (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have h₅ : defect L.zeroSpace x ≤ releaseCost m K * r := by
    apply (defect_le hw x).trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ (L.J v) _).trans
    rw [← map_sub,L.J.norm_map,hv]
    apply (add_le_add h₂ ((h v).trans (mul_le_mul_of_nonneg_left h₄ hk))).trans
    unfold releaseCost; exact le_of_eq (by ring)
  have hf := pow_le_pow_left₀ (norm_nonneg _) h₅ 2
  rw [mul_pow,show r^2 = L.jetEnergy x from sq_sqrt he] at hf
  exact hf

end Lift

variable {d : X → X → ℝ} {D : (Fin m → X) → E →ₗ[ℝ] Y}

theorem uniform_jet_gap (B : Bundle μ d N K R ℓ D) (A) (L : Lift μ m (D A) H Z) (x) :
    defect L.zeroSpace x ^ 2 ≤ releaseCost m (uniformCost m K R) ^ 2 * L.jetEnergy x :=
  L.bound (zero_le_one.trans (uniform_ge m R B.single)) (B.gap A) x

end Laughlin.Jets

