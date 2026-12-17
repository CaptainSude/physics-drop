import Laughlin.Wronskian
import Laughlin.Hilbert

/-!
# One-particle singular values at both ends of the spectrum

An elementary minimax argument. Among k+1 singular vectors a nonzero
linear combination kills the first k residual coefficients. Apply the
balanced multiplier estimate on this vector. We do this at both ends of
the ordered list, with no dimension factor.
-/
noncomputable section
namespace Laughlin.Jets
open Polynomial Finset Module

variable {n q k : ℕ} {S U : ℝ} {a b : ℂ}

def mix (p : Fin n → ℂ[X]) (J : Fin k → Fin n) : (Fin k → ℂ) →ₗ[ℂ] ℂ[X] where
  toFun x := ∑ i, C (x i) * p (J i)
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' z x := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,← Finset.mul_sum,
      RingHom.id_apply,Polynomial.smul_eq_C_mul]

theorem mix_degree {p : Fin n → ℂ[X]} (hq : 2 ≤ q)
    (hp : ∀ i, (p i).natDegree + 2 ≤ q) (J : Fin k → Fin n) (x) :
    (mix p J x).natDegree + 2 ≤ q := by
  have h : (mix p J x).natDegree ≤ q-2 := by
    change (∑ i, C (x i) * p (J i)).natDegree ≤ q-2
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    have := hp (J i)
    omega
  omega

theorem high_vector (p : Fin n → ℂ[X]) (J : Fin (k+1) → Fin n) :
    ∃ x, 0 < ∑ i, ‖x i‖^2 ∧ High k (mix p J x) := by
  let T : (Fin (k+1) → ℂ) →ₗ[ℂ] (Fin k → ℂ) :=
    LinearMap.pi fun i ↦ (lcoeff ℂ i.val).comp (mix p J)
  have hk : LinearMap.ker T ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨x,hx,hz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨x,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    change x i ≠ 0 at hi
    exact sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr hi) _⟩
  intro j hj
  exact congrFun (LinearMap.mem_ker.mp hx) (⟨j,hj⟩ : Fin k)

/-- An SVD in a spherical chart. The right singular vectors are
(ζ²−b²)pᵢ, and their images are (ζ²−a²)pᵢ. The two displayed identities
are the usual orthogonal-basis norm identities for arbitrary subfamilies. -/
structure Frame (n q : ℕ) (S : ℝ) (a b : ℂ) where
  flux : 3 ≤ q
  scale : ((2*q-2:ℕ):ℝ) ≤ S
  p : Fin n → ℂ[X]
  deg : ∀ i, (p i).natDegree + 2 ≤ q
  s : Fin n → ℝ
  pos : ∀ i, 0 < s i
  order : Antitone s
  base : ∀ {k} (J : Fin k → Fin n), Function.Injective J → ∀ x,
    sq q S (quad b * mix p J x) = ∑ i, ‖x i‖^2
  image : ∀ {k} (J : Fin k → Fin n), Function.Injective J → ∀ x,
    sq q S (quad a * mix p J x) = ∑ i, (s (J i) * ‖x i‖)^2

namespace Frame
variable (F : Frame n q S a b)

include F in
theorem scale' : (q:ℝ) ≤ S := by
  apply le_trans _ F.scale
  exact_mod_cast (show q ≤ 2*q-2 by have := F.flux; omega)

theorem deg_mix (J : Fin k → Fin n) (x) :
    (mix F.p J x).natDegree + 2 ≤ q :=
  mix_degree (by have := F.flux; omega) F.deg J x

theorem lower (J : Fin k → Fin n) (hJ : Function.Injective J) (x)
    {z : ℝ} (hz : ∀ i, z ≤ F.s (J i)) (hz' : 0 ≤ z) :
    z * size q S (quad b * mix F.p J x) ≤ size q S (quad a * mix F.p J x) := by
  apply (sq_le_sq₀ (mul_nonneg hz' (size_nn ..)) (size_nn ..)).mp
  rw [mul_pow,size_sq F.scale',size_sq F.scale',F.base J hJ,F.image J hJ,mul_sum]
  exact sum_le_sum fun i _ ↦ by rw [mul_pow]; gcongr; exact hz i

theorem upper (J : Fin k → Fin n) (hJ : Function.Injective J) (x)
    {z : ℝ} (hz : ∀ i, F.s (J i) ≤ z) (hz' : 0 ≤ z) :
    size q S (quad a * mix F.p J x) ≤ z * size q S (quad b * mix F.p J x) := by
  apply (sq_le_sq₀ (size_nn ..) (mul_nonneg hz' (size_nn ..))).mp
  rw [mul_pow,size_sq F.scale',size_sq F.scale',F.base J hJ,F.image J hJ,mul_sum]
  exact sum_le_sum fun i _ ↦ by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (F.pos _).le (hz i) _) (sq_nonneg _)

theorem base_pos {J : Fin k → Fin n} (hJ : Function.Injective J)
    {x : Fin k → ℂ} (hx : 0 < ∑ i, ‖x i‖^2) : 0 < size q S (quad b * mix F.p J x) := by
  unfold size; rw [F.base J hJ]; exact Real.sqrt_pos.mpr hx


theorem bounded (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (i : Fin n) :
    F.s i ≤ stretch U ∧ 1 ≤ stretch U * F.s i := by
  let J : Fin 1 → Fin n := fun _ ↦ i
  have hJ : Function.Injective J := Function.injective_of_subsingleton _
  obtain ⟨x,hx,_⟩ := high_vector (k := 0) F.p J
  have hp := F.base_pos hJ hx
  constructor
  · apply le_of_mul_le_mul_right _ hp
    exact (F.lower J hJ x (z := F.s i) (fun _ ↦ le_rfl) (F.pos _).le).trans
      (compare F.scale' (F.deg_mix J x) ha hb)
  · apply le_of_mul_le_mul_right _ hp
    rw [one_mul,mul_assoc]
    exact (compare F.scale' (F.deg_mix J x) hb ha).trans (mul_le_mul_of_nonneg_left
      (F.upper J hJ x (fun _ ↦ le_rfl) (F.pos i).le) (stretch_pos U).le)

theorem top (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (i : Fin n) :
    ((i.val:ℝ)+1) * (F.s i-1) ≤ cost U := by
  let J : Fin (i.val+1) → Fin n := Fin.castLE i.isLt
  have hJ : Function.Injective J := fun j k h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)
  have hj : ∀ j, F.s i ≤ F.s (J j) :=
    fun j ↦ F.order (show J j ≤ i from Nat.lt_succ_iff.mp j.isLt)
  obtain ⟨x,hx,hh⟩ := high_vector F.p J
  apply le_of_mul_le_mul_right _ (F.base_pos hJ hx)
  rw [mul_assoc]
  apply le_trans _ (high_error F.scale' (F.deg_mix J x) ha hb hh)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_mul,one_mul]
  exact (sub_le_sub (F.lower J hJ x hj (F.pos i).le) le_rfl).trans (le_abs_self _)

theorem bottom (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ U) (i : Fin n) :
    ((i.rev.val:ℝ)+1) * (1-F.s i) ≤ cost U := by
  let J := fun j : Fin (i.rev.val+1) ↦ (Fin.castLE i.rev.isLt j).rev
  have hJ : Function.Injective J := by
    intro j k h
    apply Fin.ext
    have h' := congrArg Fin.rev h
    simp only [J,Fin.rev_rev] at h'
    exact congrArg (Fin.val (n := n)) h'
  have hj : ∀ j, F.s (J j) ≤ F.s i := by
    intro j
    apply F.order
    apply Fin.rev_le_rev.mp
    simp only [J,Fin.rev_rev]
    exact Nat.lt_succ_iff.mp j.isLt
  obtain ⟨x,hx,hh⟩ := high_vector F.p J
  apply le_of_mul_le_mul_right _ (F.base_pos hJ hx)
  rw [mul_assoc]
  apply le_trans _ (high_error F.scale' (F.deg_mix J x) ha hb hh)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sub_mul,one_mul,abs_sub_comm]
  exact (sub_le_sub le_rfl (F.upper J hJ x hj (F.pos i).le)).trans (le_abs_self _)

end Frame
end Laughlin.Jets

