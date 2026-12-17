import Laughlin.DensityDrop

/-!
# Three observable features in order of increasing radius

The slope is taken with respect to u. The curvature factors for both
closed paths are included in the estimates.
-/
noncomputable section
namespace Laughlin.Guest
open MeasureTheory Real Filter Set
open scoped Topology

variable {k q u v b c M : ℝ} {N n : ℕ} {f : ℝ → ℝ}
variable {C U ε : ℝ} {g : ℕ → ℝ → ℝ}

def Features (q : ℝ) (N : ℕ) (f : ℝ → ℝ) (ε M u v w : ℝ) :=
  q/6 < u ∧ u < v ∧ v < w ∧ w < M ∧ 2*M < (N:ℝ) ∧
    q/3+ε < deficit (background 3 q N) f u ∧
    background 3 q N+ε < f v ∧
    q+ε < q - (1-w/N)*w*slope f w ∧
    q+ε < q - √(1-w/N)*w*slope f w

theorem raised {e w z : ℝ} (hq : 0 < q) (he : 0 < e) (hw : q/6 < w)
    (hs : slope f w < -e) (hz : 1/2 ≤ z) :
    q+q/12*e < q-z*w*slope f w := by
  have h : q/12 < z*w := by
    linarith only [mul_lt_mul_of_pos_left hw (by norm_num : (0:ℝ) < 1/2),
      mul_le_mul_of_nonneg_right hz ((by positivity : 0 < q/6).trans hw).le]
  have hp : 0 < q/12 := by positivity
  have hy := mul_lt_mul_of_pos_left hs (hp.trans h)
  linarith only [hy,mul_lt_mul_of_pos_right h he]

theorem Ordered.features (O : Ordered q g) (hq : 0 < q) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ᶠ n in atTop,
      ∃ u v w, Features q (n+1) (g n) ε M u v w := by
  obtain ⟨M,δ,η,e,hM,hδ,hη,he,h⟩ := O
  let ε := min δ (min η (q/12*e))
  have h₁ : ε ≤ δ := min_le_left ..
  have h₂ : ε ≤ η := (min_le_right ..).trans (min_le_left ..)
  have h₃ : ε ≤ q/12*e := (min_le_right ..).trans (min_le_right ..)
  refine ⟨ε,M,by unfold ε; positivity,hM,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hn,u,v,w,hu,hv,hw,hw',hd,hg,hs⟩ := hn
  have hz : 1/2 ≤ 1-w/↑(n+1:ℕ) := by
    rw [le_sub_comm,div_le_iff₀ (by positivity)]
    linarith only [hn,hw']
  have hz' : 1/2 ≤ √(1-w/↑(n+1:ℕ)) :=
    (le_sqrt (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans hz)).mpr (by linarith)
  have hr {z : ℝ} (h : 1/2 ≤ z) := raised hq he (hu.trans (hv.trans hw)) hs h
  exact ⟨u,v,w,hu,hv,hw,hw',hn,(add_le_add_left h₁ _).trans_lt hd,
    (add_le_add_left h₂ _).trans_lt hg,(add_le_add_left h₃ _).trans_lt (hr hz),
    (add_le_add_left h₃ _).trans_lt (hr hz')⟩

end Laughlin.Guest
