import Laughlin.PolarExpansion

/-! # A finite monomial table independent of the ambient flux -/
noncomputable section
namespace Laughlin.Rim
open Chart Finset
variable {n m q : ℕ}

structure Table (m n : ℕ) where
  rows : Finset (Index n)
  coeff : Index n → ℂ
  cap : ∀ e ∈ rows, ∀ i, e i ≤ flux n m
  sum : ∀ e ∈ rows, total e = level m n
  value : ∀ z, polarWave m z = ∑ e ∈ rows, coeff e * power e z

theorem table_exists (m n : ℕ) : Nonempty (Table m n) := by
  classical
  obtain ⟨ι,u,a,e,hb,hd,hv⟩ := expansion m n
  refine ⟨⟨univ.image e,fun j ↦ ∑ i with e i = j, a i,?_,?_,?_⟩⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hb i
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact hd i
  intro z
  rw [hv,← sum_fiberwise_of_maps_to (s := univ) (t := univ.image e)
    (g := e) (fun i _ ↦ mem_image_of_mem e (mem_univ i))]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

def table (m n : ℕ) := Classical.choice (table_exists m n)

theorem Table.nonzero (T : Table m n) : ∃ e ∈ T.rows, T.coeff e ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_regular (n := n) (0 : Config m)
  have h : polarWave m x ≠ 0 := wave_ne hx
  rw [T.value] at h
  obtain ⟨e,he,hc⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨e,he,(mul_ne_zero_iff.mp hc).1⟩

def tail (e : Index (n+1)) : Index n := e ∘ Fin.succ

theorem head_total (e : Index (n+1)) : total e = e 0 + total (tail e) :=
  Fin.sum_univ_succ _

theorem head_power (e : Index (n+1)) (t : ℂ) (z : Config n) :
    power e (Fin.cons t z) = t^(e 0)*power (tail e) z := by
  simp only [power,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,tail,Function.comp_apply]

theorem tail_injective {e f : Index (n+1)} (hd : total e = total f) (he : tail e = tail f) :
    e = f := by
  rw [head_total,head_total f,he] at hd
  funext i
  cases i using Fin.cases with
  | zero => exact Nat.add_right_cancel hd
  | succ i => exact congrFun he i

end Laughlin.Rim
