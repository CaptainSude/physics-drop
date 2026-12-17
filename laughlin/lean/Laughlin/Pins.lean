import Laughlin.Hilbert

/-!
# A uniform gap for a fixed number of pins

The inputs are a bulk gap, the gap for a single compressed occupation, and the
canonical relations for annihilation. We give an explicit tolerance for the
mixed anticommutator. The next module supplies it by filtering the creation
operator. All estimates hold in the whole Fock space.
-/

noncomputable section
open scoped RealInnerProductSpace
namespace Laughlin

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The finite-dimensional spectral inputs. The coefficient 25 corresponds to a
bulk gap of 1/25. The one-pin input is the distance form of the lower singular
value 1/K on the zero space. K is independent of the dimension. -/
structure Electronic (E ι : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (K : ℝ) where
  Z : Submodule ℝ E
  H : E → ℝ
  C : ι → E →ₗ[ℝ] E
  create : ι → E →ₗ[ℝ] E
  bulk : ∀ u, defect Z u ^ 2 ≤ 25 * H u
  zero : ∀ u ∈ Z, H u = 0
  contraction : ∀ i u, ‖C i u‖ ≤ ‖u‖
  adj : ∀ i u v, ⟪C i u, v⟫ = ⟪u, create i v⟫
  car : ∀ i j u, C i (C j u) = -C j (C i u)
  preserve : ∀ i u, u ∈ Z → C i u ∈ Z
  one_le : 1 ≤ K
  single : ∀ i u, u ∈ Z → defect (Z ⊓ LinearMap.ker (C i)) u ≤ K * ‖C i u‖

namespace Electronic

variable {K : ℝ} (M : Electronic E ι K)

/-- Creation projected onto the whole unpinned kernel. -/
def D (i : ι) := M.Z.starProjection.toLinearMap.comp (M.create i)

theorem adjoint (i : ι) : AdjointOn M.Z (M.C i) (M.D i) := by
  intro u hu v _
  change ⟪M.C i u, v⟫ = ⟪u, M.Z.starProjection (M.create i v)⟫
  rw [← M.Z.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hu,
    M.adj]

/-- Common zero space after imposing the pins in I. -/
def survivors (I : Finset ι) : Submodule ℝ E where
  carrier := {u | u ∈ M.Z ∧ ∀ i ∈ I, M.C i u = 0}
  add_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨M.Z.add_mem hu hv, fun i hi ↦ by rw [map_add, hu' i hi, hv' i hi, add_zero]⟩
  zero_mem' := ⟨M.Z.zero_mem, fun _ _ ↦ map_zero _⟩
  smul_mem' := by
    rintro a u ⟨hu, hu'⟩
    exact ⟨M.Z.smul_mem _ hu, fun i hi ↦ by rw [map_smul, hu' i hi, smul_zero]⟩

@[simp] theorem mem_survivors {I : Finset ι} {u : E} :
    u ∈ M.survivors I ↔ u ∈ M.Z ∧ ∀ i ∈ I, M.C i u = 0 := Iff.rfl

@[simp] theorem survivors_empty : M.survivors ∅ = M.Z := by ext; simp

theorem survivors_insert [DecidableEq ι] (I : Finset ι) (i : ι) :
    M.survivors (insert i I) = M.survivors I ⊓ LinearMap.ker (M.C i) := by
  ext
  simp [and_comm, and_left_comm]

/-- Commutator tolerance for the *compressed* adjoint. -/
def Mixed (I : Finset ι) (δ : ℝ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ y ∈ M.Z,
    ‖M.C i (M.D j y) + M.D j (M.C i y)‖ ≤ δ * ‖y‖

/-- A stronger induction invariant than a gap just on the bulk kernel. -/
def Coercive (I : Finset ι) (L : ℝ) : Prop :=
  ∀ (u : E) (r : ℝ), 0 ≤ r → defect M.Z u ≤ r → (∀ i ∈ I, ‖M.C i u‖ ≤ r) →
    defect (M.survivors I) u ≤ L * r

variable {M} {I : Finset ι} {L δ : ℝ} {b : ι}

/-- For y in the actual image of the previous zero space under the new
annihilator, creation of y has small leakage out of the previous zero space. -/
theorem leakage [DecidableEq ι] (prev : M.Coercive I L) (hb : b ∉ I)
    (hδ : 0 ≤ δ) (hm : M.Mixed (insert b I) δ)
    {v : E} (hv : v ∈ M.survivors I) :
    defect (M.survivors I) (M.D b (M.C b v)) ≤ L * (δ * ‖M.C b v‖) := by
  have hr := mul_nonneg hδ (norm_nonneg (M.C b v))
  apply prev _ _ hr
  · rw [defect_of_mem (show M.D b (M.C b v) ∈ M.Z from M.Z.starProjection_apply_mem _)]
    exact hr
  intro i hi
  have hn : i ≠ b := fun e ↦ hb (e ▸ hi)
  have h := hm i (Finset.mem_insert_of_mem hi) b (Finset.mem_insert_self _ _) hn _
    (M.preserve b v hv.1)
  rw [M.car, hv.2 i hi, map_zero, neg_zero, map_zero, add_zero] at h
  exact h

/-- The new annihilator restricted to the old zero space retains at least
half of its original nonzero singular value bound. -/
theorem restricted [DecidableEq ι] (prev : M.Coercive I L) (hb : b ∉ I)
    (hδ : 0 ≤ δ) (hm : M.Mixed (insert b I) δ) (small : 2*K*L*δ ≤ 1)
    {w : E} (hw : w ∈ M.survivors I) :
    defect (M.survivors (insert b I)) w ≤ 2*K * ‖M.C b w‖ := by
  have hK : 0 ≤ K := le_trans zero_le_one M.one_le
  rw [M.survivors_insert]
  apply restrict_lower (D := M.D b) (by positivity) _ _ hw
  · exact fun u hu v hv ↦ M.adjoint b u hu.1 _ (M.preserve b v hv.1)
  intro v hv
  have hd := dual_lower (M.adjoint b) (M.preserve b) (M.single b) hv.1
  have hl := leakage prev hb hδ hm hv
  let y := M.C b v
  let z := M.D b y
  have hh : ‖y‖ ≤ K * (L * (δ * ‖y‖) + ‖(M.survivors I).starProjection z‖) :=
    hd.trans (mul_le_mul_of_nonneg_left
      ((norm_le_norm_sub_add z ((M.survivors I).starProjection z)).trans (add_le_add_right hl _)) hK)
  have hs := mul_le_mul_of_nonneg_right small (norm_nonneg y)
  change ‖y‖ ≤ 2*K * ‖(M.survivors I).starProjection z‖
  linarith only [hh, hs]

theorem step [DecidableEq ι] (prev : M.Coercive I L) (hb : b ∉ I)
    (hL : 1 ≤ L) (hδ : 0 ≤ δ) (hm : M.Mixed (insert b I) δ) (small : 2*K*L*δ ≤ 1) :
    M.Coercive (insert b I) (L * (1 + 4*K)) := by
  intro u r hr hu hC
  have hK : 0 ≤ K := le_trans zero_le_one M.one_le
  let w := (M.survivors I).starProjection u
  have hw : w ∈ M.survivors I := (M.survivors I).starProjection_apply_mem u
  have hp : ‖u - w‖ ≤ L * r :=
    prev u r hr hu (fun i hi ↦ hC i (Finset.mem_insert_of_mem hi))
  have hbnd : ‖M.C b w‖ ≤ L * r + r := by
    apply (norm_le_norm_sub_add _ (M.C b u)).trans
    rw [norm_sub_rev, ← map_sub]
    exact add_le_add ((M.contraction b _).trans hp) (hC b (Finset.mem_insert_self _ _))
  let F := M.survivors (insert b I)
  calc
    defect F u ≤ ‖u - F.starProjection w‖ := defect_le (F.starProjection_apply_mem w) u
    _ ≤ ‖u - w‖ + defect F w := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L*r + 2*K * ‖M.C b w‖ := add_le_add hp (restricted prev hb hδ hm small hw)
    _ ≤ L*r + 2*K * (L*r + r) := by gcongr
    _ ≤ L*(1 + 4*K)*r := by
      linarith only [mul_le_mul_of_nonneg_right hL (mul_nonneg hK hr)]

/-- Uniform cost and tolerance depend only on K and the number of pins. -/
def cost (K : ℝ) (m : ℕ) : ℝ := (1 + 4*K)^m

theorem cost_one {m : ℕ} (h : 1 ≤ K) : 1 ≤ cost K m :=
  one_le_pow₀ (by linarith)

def tolerance (K : ℝ) (m : ℕ) : ℝ := 1 / (2*K*cost K m)

theorem tolerance_pos {m : ℕ} (h : 1 ≤ K) : 0 < tolerance K m := by
  have hc := cost_one (m := m) h
  unfold tolerance
  positivity

theorem coercivity (hδ : 0 ≤ δ) (hm : M.Mixed I δ)
    (small : 2*K*cost K I.card * δ ≤ 1) : M.Coercive I (cost K I.card) := by
  classical
  have hK : 0 ≤ K := le_trans zero_le_one M.one_le
  induction I using Finset.induction_on with
  | empty =>
    intro u r _ hu _
    simpa [cost] using hu
  | @insert b I hb ih =>
    have hm' : M.Mixed I δ := fun i hi j hj ↦
      hm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hb] at small ⊢
    have hs : 2*K*cost K I.card * δ ≤ 1 := by
      refine le_trans ?_ small
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + 4*K) (Nat.le_succ I.card))
        (by positivity)) hδ
    rw [show cost K (I.card+1) = cost K I.card * (1+4*K) by simp [cost, pow_succ]]
    exact step (ih hm' hs) hb (cost_one M.one_le) hδ hm hs

variable (M)

/-- Quadratic form of the positive Hamiltonian with ordinary coherent pins. -/
def energy (I : Finset ι) (u : E) := M.H u + ∑ i ∈ I, ‖M.C i u‖ ^ 2

theorem H_nonneg (u : E) : 0 ≤ M.H u := by
  linarith only [M.bulk u, sq_nonneg (defect M.Z u)]

theorem le_energy (I : Finset ι) (u : E) : M.H u ≤ M.energy I u :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem energy_zero_iff (I : Finset ι) (u : E) :
    M.energy I u = 0 ↔ u ∈ M.survivors I := by
  constructor
  · intro h
    have hH := M.le_energy I u
    have h0 : defect M.Z u ^ 2 ≤ 0 := by linarith only [M.bulk u, hH, h]
    have he : u = M.Z.starProjection u :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))))
    refine ⟨Submodule.starProjection_eq_self_iff.mp he.symm, fun i hi ↦ ?_⟩
    have hg := Finset.single_le_sum (f := fun j ↦ ‖M.C j u‖^2)
      (fun j _ ↦ sq_nonneg _) hi
    unfold energy at h
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    exact le_antisymm (by linarith only [h, hg, M.H_nonneg u]) (sq_nonneg _)
  · intro h
    unfold energy
    rw [M.zero u h.1, Finset.sum_eq_zero (fun i hi ↦ by simp [h.2 i hi]), add_zero]

/-- The uniform many-pin gap. In spectral language the lower bound for the
positive spectrum is 1 / (25 (1 + 4K)^(2m)). -/
theorem gap {I : Finset ι} (hm : M.Mixed I (tolerance K I.card)) (u : E) :
    defect (M.survivors I) u ^ 2 ≤ 25 * cost K I.card ^ 2 * M.energy I u := by
  have hK := M.one_le
  have hc := cost_one (m := I.card) hK
  have hpos : 0 < 2*K*cost K I.card := by positivity
  have hs : 2*K*cost K I.card * tolerance K I.card ≤ 1 := by
    unfold tolerance
    rw [mul_one_div, div_self hpos.ne']
  have hE := le_trans (M.H_nonneg u) (M.le_energy I u)
  let r := Real.sqrt (25 * M.energy I u)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = 25 * M.energy I u := Real.sq_sqrt (by positivity)
  have hb : defect M.Z u ≤ r := by
    apply (sq_le_sq₀ (show 0 ≤ defect M.Z u from norm_nonneg _) hr).mp
    linarith only [M.bulk u, M.le_energy I u, hr2]
  have hp : ∀ i ∈ I, ‖M.C i u‖ ≤ r := by
    intro i hi
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    have hg := Finset.single_le_sum (f := fun j ↦ ‖M.C j u‖^2)
      (fun j _ ↦ sq_nonneg _) hi
    unfold energy at hr2 hE
    linarith only [hr2, hg, M.H_nonneg u, hE]
  have h := coercivity (tolerance_pos hK).le hm hs u r hr hb hp
  calc
    _ ≤ (cost K I.card * r)^2 := pow_le_pow_left₀ (norm_nonneg _) h _
    _ = _ := by rw [mul_pow, hr2]; ring

end Electronic
end Laughlin
