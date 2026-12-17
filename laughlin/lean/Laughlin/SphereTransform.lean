import Laughlin.NormalLimit
import Laughlin.PolarReadout

/-! # From the polar spin polynomial to the planar function -/
noncomputable section
namespace Laughlin.Rim
open Finset Filter
open scoped Topology
variable {n m q j : ℕ} {pair : Bool}
  {ι : Type*} {l : Filter ι} {Q : ι → ℕ} {c : ι → ℕ → ℝ} {p : ℕ → ℝ}
  {z : ι → ℂ} {u : ℂ}

open Chart

def zoom (m : ℕ) (pair : Bool) (n : ℕ) := (flux (n+2) m:ℝ) / size pair n
def constant (pair : Bool) : ℝ := if pair then 9 else 3

def continuation (m : ℕ) (pair : Bool) (n : ℕ) (z : ℂ) :=
  (multiplier m pair n:ℂ) * weighted (flux (n+2) m) (filled m pair n) (zoom m pair n*z)
def extension (m : ℕ) (pair : Bool) (z : ℂ) :=
  (constant pair:ℂ) * poisson (limit m pair) (3*z)
def curve (m : ℕ) (pair : Bool) (u : ℝ) := (extension m pair u).re

theorem size_large (pair : Bool) : Tendsto (fun n ↦ (size pair n:ℝ)) atTop atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop_mono (fun n ↦ show n ≤ size pair n by cases pair <;> simp [size]) tendsto_id

theorem zoom_limit (m : ℕ) (p : Bool) : Tendsto (zoom m p) atTop (𝓝 3) := by
  have h := tendsto_const_nhds (x := (3:ℝ)) (f := (atTop : Filter ℕ))
  let b := (m:ℝ) - if p then 0 else 3
  have ht := h.add ((size_large p).const_div_atTop b)
  rw [add_zero] at ht
  refine ht.congr fun i ↦ ?_
  change 3 + b/size p i = _
  dsimp only [zoom,b,flux]
  cases p <;> simp [size] <;> field_simp; ring

theorem transport_limit (m : ℕ) : Tendsto (fun n ↦ Transport.factor (n+2) m) atTop (𝓝 3) := by
  have h := (zoom_limit m false).add ((size_large false).const_div_atTop 1)
  rw [add_zero] at h
  refine h.congr fun i ↦ ?_
  exact (add_div _ _ _).symm

theorem multiplier_limit (m : ℕ) (p : Bool) : Tendsto (multiplier m p) atTop (𝓝 (constant p)) := by
  cases p with
  | false => exact transport_limit m
  | true =>
    have hh : Tendsto (fun n ↦ ((n+2:ℕ):ℝ)/(n+1:ℕ)) atTop (𝓝 1) := by
      have he := (tendsto_const_nhds (x := (1:ℝ))).add ((size_large true).const_div_atTop 1)
      rw [add_zero] at he
      apply he.congr
      intro n
      change 1+1/((n+1:ℕ):ℝ) = _
      push_cast; field_simp; ring
    have ht := hh.mul ((transport_limit m).pow 2)
    rw [one_mul,show (3:ℝ)^2 = 9 by norm_num] at ht
    exact ht

theorem on_real (q : ℕ) (hq : 0 < q) (p : ℕ → ℝ) (x : ℝ) :
    weighted q p ((q:ℂ)*x) = (polynomial q p x : ℂ) := by
  have hn : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [weighted,polynomial,Complex.ofReal_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_div_cancel_left₀ _ hn,term,ratio,bin]
  push_cast
  rw [mul_pow]
  field_simp

theorem restrict (m) (p) (n) (u : ℝ) :
    continuation m p n u = (finiteCurve m p n u : ℂ) := by
  have hq : 0 < flux (n+2) m := by unfold flux; omega
  rw [continuation,finiteCurve,Complex.ofReal_mul,← on_real _ hq]
  simp only [zoom,Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div,mul_div_assoc]

theorem Uniform.normal {C g : ℝ} (H : Uniform m C g) (p : Bool) :
    NormalLimit (continuation m p) (extension m p) := by
  have he := rescale (flux_grows m) (c := filled m p) (p := limit m p)
    (H.filled_bounds.mono fun _ h ↦ h p) (fun j ↦ (H.both p j).1)
    (multiplier_limit m p) (zoom_limit m p)
  simpa only [Complex.ofReal_ofNat] using he

end Laughlin.Rim
