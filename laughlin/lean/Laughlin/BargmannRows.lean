import Laughlin.BargmannNorm

/-! # Keeping one coordinate and integrating the remaining rows -/
noncomputable section
namespace Laughlin.Rim
open Chart MeasureTheory Real Finset Filter
open scoped ComplexConjugate Topology ENNReal
variable {n m q i j : ℕ}

variable {ι : Type*} {s : Finset ι} {a : ι → ℂ} {e : ι → Index (n+1)}

theorem Table.plane (T : Table m n) : mass Rim.plane m n = T.sumWeight T.rows flat := by
  rw [mass]
  simp_rw [T.value]
  exact plane_parseval (b := id) (Set.injOn_id _) T.coeff

theorem mass_pos (m n) : 0 < mass plane m n := by
  rw [(table m n).plane]
  exact (table ..).denominator

def slice (m n : ℕ) (y : ℂ) :=
  ∫ z, ‖polarWave m (Fin.cons y z)‖^2 ∂Tracer.configMeasure plane n

theorem planar_section (h : Set.InjOn e s)
    (ht : ∀ i ∈ s, ∀ j ∈ s, total (e i) = total (e j))
    (hw : ∀ z, polarWave m z = ∑ i ∈ s, a i * power (e i) z) (y : ℂ) :
    slice m n y = ∑ i ∈ s,
      (flat (e i 0))⁻¹ * (‖y‖^2)^(e i 0) * (‖a i‖^2 * volume flat (e i)) := by
  have hi : Set.InjOn (fun i ↦ tail (e i)) s :=
    fun _ hx _ hy he ↦ h hx hy (tail_injective (ht _ hx _ hy) he)
  have h₁ (z : Config n) :
      polarWave m (Fin.cons y z) = ∑ i ∈ s, (a i*y^(e i 0))*power (tail (e i)) z := by
    simp_rw [hw,head_power,mul_assoc]
  rw [slice]
  simp_rw [h₁]
  rw [plane_parseval hi]
  refine sum_congr rfl fun i _ ↦ ?_
  have hv : volume flat (e i) = flat (e i 0)*volume flat (tail (e i)) := Fin.prod_univ_succ _
  have hp : 0 < flat (e i 0) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [norm_mul,norm_pow,mul_pow,← pow_mul,← pow_mul, Nat.mul_comm 2,hv]
  field_simp

theorem condition (z : Config n) : polarWave 0 (Fin.cons 0 z) = polarWave 3 z := by
  rw [firstSlice_eval,← Polynomial.coeff_zero_eq_eval_zero]
  exact at_origin 0 z

theorem conditional (T : Table 0 (n+2)) (z : Config (n+1)) :
    polarWave 3 z = ∑ e ∈ T.rows with e 0 = 0, T.coeff e * power (tail e) z := by
  rw [← condition,T.value,sum_filter]
  apply sum_congr rfl
  intro e _
  rw [head_power]
  split
  · next h => rw [h,pow_zero,one_mul]
  next h => rw [zero_pow h,zero_mul,mul_zero]

theorem tail_same (T : Table 0 (n+2)) (i) (hi : i ∈ T.rows.filter fun e ↦ e 0 = 0)
    (j) (hj : j ∈ T.rows.filter fun e ↦ e 0 = 0) :
    total (tail i) = total (tail j) := by
  have he := (T.sum _ (mem_filter.mp hi).1).trans (T.sum _ (mem_filter.mp hj).1).symm
  rwa [head_total,head_total j,(mem_filter.mp hi).2,(mem_filter.mp hj).2,zero_add,zero_add] at he

theorem tail_unique (T : Table 0 (n+2)) : Set.InjOn (tail (n := n+1)) (T.rows.filter fun e ↦ e 0 = 0) :=
  fun _ hi _ hj he ↦ tail_injective
    ((T.sum _ (mem_filter.mp hi).1).trans (T.sum _ (mem_filter.mp hj).1).symm) he

end Laughlin.Rim
