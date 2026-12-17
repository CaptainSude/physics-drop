import Laughlin.Detour
import Laughlin.Annulus

/-!
# From a local derivative to a one-pin comparison

The sphere input is a short great-circle arc and an arc on a single
latitude. The paths may be continued smoothly past both endpoints.
No assertion about avoiding a finite family of obstacles is an input.
-/
noncomputable section
open MeasureTheory Real Finset
namespace Laughlin.Tracer

variable {X : Type*} {d : X → X → ℝ} {m : ℕ}

/-- The speed is measured on the unit sphere. Both elementary arc lengths
are bounded by ten times the corresponding half-chord radius. -/
structure Routes (d : X → X → ℝ) where
  motion : (ℝ → X) → ℝ → Prop
  velocity : ∀ γ v, motion γ v → 0 ≤ v
  continuous : ∀ γ v, motion γ v → ∀ y, Continuous (fun t ↦ d (γ t) y)
  shortest : ∀ x y, ∃ γ v, motion γ v ∧ γ 0 = x ∧ γ 1 = y ∧ v ≤ 10*d x y
  latitude : ∀ x y c r, 0 < r → r < 1 → d x c = r → d y c = r →
    ∃ γ v, motion γ v ∧ γ 0 = x ∧ γ 1 = y ∧ v ≤ 10*r ∧ ∀ t, d (γ t) c = r

/-- The derivative estimate required at separation r, per unit speed. -/
def Controls (R : Routes d) (F : (Fin m → X) → ℝ) (r E : ℝ) :=
  ∀ (A : Fin m → X) i γ v, R.motion γ v → ∀ t, Apart d r (Function.update A i (γ t)) →
    ∃ z, HasDerivAt (fun u ↦ F (Function.update A i (γ u))) z t ∧ |z| ≤ v*E

def stationary (d : X → X → ℝ) (r : ℝ) (A : Fin m → X) (i : Fin m) :=
  ∀ j k, j ≠ i → k ≠ i → j ≠ k → r ≤ d (A j) (A k)

def clearOf (d : X → X → ℝ) (r : ℝ) (A : Fin m → X) (i : Fin m) (x : X) :=
  ∀ j, j ≠ i → r ≤ d x (A j)

variable [MeasurableSpace X] {μ : Measure X} {R : Routes d}
  {A : Fin m → X} {i : Fin m} {r E D : ℝ} {F : (Fin m → X) → ℝ}
  (G : SphereArea μ d)
include G

theorem apart_update {x : X} (hs : stationary d (2*r) A i) (hr : 0 < r)
    (h : clearOf d r A i x) : Apart d r (Function.update A i x) := by
  intro j k hjk
  by_cases hj : j = i
  · subst j
    rw [Function.update_self,Function.update_of_ne hjk.symm]
    exact h k hjk.symm
  by_cases hk : k = i
  · subst k
    rw [Function.update_self,Function.update_of_ne hj,G.symm]
    exact h _ hj
  rw [Function.update_of_ne hj,Function.update_of_ne hk]
  exact (by linarith : r ≤ 2*r).trans (hs _ _ hj hk hjk)

theorem boundary_clear (hs : stationary d (2*r) A i) {x : X} {k : Fin m} (hk : k ≠ i)
    (hx : d x (A k) = r) : clearOf d r A i x := by
  intro j hj
  by_cases h : j = k
  · rw [h,hx]
  have ht := G.triangle (A k) x (A j)
  rw [G.symm (A k) x,hx] at ht
  linarith only [ht,hs k j hk hj (Ne.symm h)]

variable (C : Controls R F r E)
include C

theorem along_boundary (hs : stationary d (2*r) A i) (hr : 0 < r) (hr' : r < 1)
    (he : 0 ≤ E) {x y : X} {k : Fin m} (hk : k ≠ i)
    (hx : d x (A k) = r) (hy : d y (A k) = r) :
    |F (Function.update A i x) - F (Function.update A i y)| ≤ 10*r*E := by
  obtain ⟨γ,v,hg,hx',hy',hv,ht⟩ := R.latitude x y _ r hr hr' hx hy
  rw [← hx',← hy']
  refine arc_bound (f := fun t ↦ F (Function.update A i (γ t))) ?_ le_rfl zero_le_one
    le_rfl (by positivity)
  intro t _
  obtain ⟨z,hz,hz'⟩ := C A i γ v hg t
    (apart_update G hs hr (boundary_clear G hs hk (ht t)))
  exact ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_right hv he)⟩

theorem one_move (hs : stationary d (2*r) A i) (hr : 0 < r) (hr' : r < 1)
    (he : 0 ≤ E) {x y : X} (hx : clearOf d r A i x) (hy : clearOf d r A i y)
    (hd : d x y ≤ D) (hrD : r ≤ D) :
    |F (Function.update A i x) - F (Function.update A i y)| ≤ 3^m * (10*D*E) := by
  obtain ⟨γ,v,hg,hx',hy',hv⟩ := R.shortest x y
  have hv' : v ≤ 10*D := by linarith
  have hD := hr.trans_le hrD
  let I := univ.erase i
  let h := fun j t ↦ d (γ t) (A j)
  let f := fun t ↦ F (Function.update A i (γ t))
  have hsafe (t) : safe I h r t ↔ clearOf d r A i (γ t) := by
    simp [safe,I,h,clearOf]
  have hb : ∀ j ∈ I, ∀ u, h j u = r → safe I h r u := fun j hj u hju ↦
    (hsafe u).mpr (boundary_clear G hs (mem_erase.mp hj).1 hju)
  have edge : ∀ j ∈ I, ∀ u w, h j u = r → h j w = r → |f u - f w| ≤ 10*D*E :=
    fun j hj u w hu hw ↦
      (along_boundary G C hs hr hr' he (mem_erase.mp hj).1 hu hw).trans
        (by gcongr)
  have hi : I.card ≤ m := by simpa using I.card_le_univ
  rw [← hx', ← hy']
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hi) (by positivity : 0 ≤ 10*D*E))
  refine detour I (by positivity) (fun _ _ ↦ R.continuous _ _ hg _) hb edge I
    (Finset.Subset.refl I) le_rfl zero_le_one le_rfl ((hsafe 0).mpr (hx'.symm ▸ hx))
    ((hsafe 1).mpr (hy'.symm ▸ hy)) (fun _ _ _ hj hn ↦ (hn hj).elim) ?_
  intro t _ ht
  obtain ⟨z,hz,hz'⟩ := C A i γ v hg t (apart_update G hs hr ((hsafe _).mp ht))
  exact ⟨z,hz,hz'.trans (mul_le_mul_of_nonneg_right hv' he)⟩

end Laughlin.Tracer

