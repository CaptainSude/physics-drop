import Laughlin.PinVelocity

/-!
# Moving the observations to a fixed frame

Here Y(u) is the second quantization of the inverse rotation. It
carries a moving field product to a fixed one, and fixed pins to
moving pins. No choice of phase for a moving ground state is needed.
-/
noncomputable section
namespace Laughlin.Transport
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace Topology
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {d : X → X → ℝ} {m n : ℕ}
   {E α β I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
   [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
   {A : Fin m → X} {K : ℝ}

structure Turn (P : Apparatus E α β I μ d A n K) (o : ℝ → Spot X) (t : ℝ) where
  Y : ℝ → (E ≃ₗᵢ[ℝ] E)
  initial : ∀ y, Y t y = y
  smooth : ∀ y, DifferentiableAt ℝ (fun u ↦ Y u y) t
  bulk : ∀ᶠ u in 𝓝 t, ∀ y, Y u (hamiltonian P.free y) = hamiltonian P.free (Y u y)
  frame : ∀ᶠ u in 𝓝 t, ∀ y, Y u (P.observe (o u) y) = P.observe (o t) (Y u y)
  pin : Fin m → ℝ → X
  anchor : ∀ i, pin i t = A i
  through : ∀ᶠ u in 𝓝 t, ∀ i y,
    Y u (P.occupation (A i) y) = P.occupation (pin i u) (Y u y)
  v : Fin m → ℝ
  lift : ∀ i, Lift P (pin i) t (v i)

namespace Turn
variable {P : Apparatus E α β I μ d A n K} {o : ℝ → Spot X} {t : ℝ} (T : Turn P o t)

def clear (s : Scale) (D r : ℝ) := ∀ i, T.v i = 0 ∨
  ∃ l, 1 ≤ l ∧ D ≤ l ∧ r ≤ s.B*l ∧ √n*T.v i ≤ s.B^2*l^2 ∧
    ∀ z, (o t).site z → l ≤ √n*d (A i) z

theorem ground : ∀ᶠ u in 𝓝 t, (hamiltonian P.free + ∑ i, P.occupation (T.pin i u))
    (T.Y u P.sector.w) = 0 := by
  filter_upwards [T.bulk,T.through] with u hb ht
  have h : hamiltonian P.pinned P.sector.w = 0 := P.pinned.generator_ground P.sector.ground
  have he := congrArg (T.Y u) h
  rw [P.resolve,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    map_add,map_sum,hb,map_zero] at he
  simp only [ht] at he
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply]; exact he

theorem labTest {i : Fin m} {l : ℝ} (hd : ∀ z, (o t).site z → l ≤ √n*d (A i) z) :
    Measurement P.fields l (√n*T.v i) (P.observe (o t)) (T.lift i).W := by
  let p := fun j ↦ (o t).site (P.fields.center j)
  have h (j : I) (hj : P.total.center j = T.pin i t) : remote P.fields p l j := by
    intro a ha
    change l ≤ √n*d (P.total.center j) (P.fields.center a)
    rw [hj,T.anchor]
    exact hd _ ha
  refine ⟨P.herm _,(T.lift i).herm (T.anchor i),p,_,_,_,rfl,P.amount_le (o t),
    P.localProduct _,?_,(T.lift i).cost⟩
  exact Packet.add (Packet.one _ _ _ (h _ (T.lift i).locB) (h _ (P.centerC _)))
    (Packet.one _ _ _ (h _ (P.centerB _)) (h _ (T.lift i).locC))

end Turn
end Laughlin.Transport
