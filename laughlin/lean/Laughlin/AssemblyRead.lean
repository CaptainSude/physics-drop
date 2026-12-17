import Laughlin.AssemblyProjection

/-! # A phase convention from a common chart evaluation -/
noncomputable section
namespace Laughlin.Transport.Assembly
open MeasureTheory Sphere Chart Real Filter Dynamics
open scoped Topology ComplexConjugate RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : Motion E} {V F : Submodule ℝ E}
  {n m : ℕ} {J : Op E} {S : Section V J n m} {x : Config m}
  {t : ℝ} {w : E}

def read (S : Section V J n m) (c : ℂ) : E →ₗ[ℝ] (Config n → ℂ) :=
  c • (LinearMap.pi S.read).comp V.orthogonalProjection.toLinearMap

theorem read_mem (S : Section V J n m) (c : ℂ) (u : V) (y) :
    read S c u y = c*S.read y u := by
  change c*S.read y (V.orthogonalProjection (u:E)) = _
  rw [Submodule.orthogonalProjection_mem_subspace_eq_self]

theorem faithful (S : Section V J n m) {c : ℂ} (hc : c ≠ 0) :
    Set.InjOn (read S c) V := by
  intro u hu v hv h
  have he : (⟨u,hu⟩ : V) = ⟨v,hv⟩ := by
    apply S.faithful
    intro y
    apply mul_left_cancel₀ hc
    rw [← read_mem,← read_mem]
    exact congrFun h y
  exact congrArg Subtype.val he

theorem complex (S : Section V J n m) (c : ℂ) (u : V) (y) :
    read S c (J u) y = Complex.I * read S c u y := by
  change read S c (↑(⟨J u,S.stable u⟩ : V):E) y = _
  rw [read_mem,read_mem,S.imaginary,mul_left_comm]

theorem multiply {f : Config n → ℂ} (h : Ordinary x f) (c : ℂ) :
    Ordinary x (fun y ↦ c * f y) := by
  constructor
  · intro y i
    obtain ⟨P,hp,hd,he⟩ := h.1 y i
    refine ⟨Polynomial.C c * P,(Polynomial.natDegree_C_mul_le _ _).trans hp,
      fun j hj ↦ dvd_mul_of_dvd_right (hd j hj) _,?_⟩
    intro t
    simp only [he,Polynomial.eval_C_mul]
  intro y i b
  simp only [h.2,mul_zero]

theorem scaled (h : Ordinary x (read S 1 w)) (c : ℂ) :
    Ordinary x (read S c w) := by
  convert multiply h c using 1
  funext y
  change c * S.read y (V.orthogonalProjection w) = c * (1 * S.read y (V.orthogonalProjection w))
  rw [one_mul]

theorem calibration (hw : w ∈ V) (hn : ‖w‖ = 1) (hd : Function.Injective x)
    (h : Ordinary x (read S 1 w)) : ∃ c : ℂ, c ≠ 0 ∧ read S c w = wave x := by
  obtain ⟨z,hz,_⟩ := point_line hd h.1 h.2
  have he : z ≠ 0 := by
    intro h0
    have hh : read S 1 w = read S 1 0 := by
      rw [map_zero]
      funext y
      rw [hz,h0,zero_mul,Pi.zero_apply]
    have hu := faithful S one_ne_zero hw V.zero_mem hh
    rw [hu,norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨z⁻¹,inv_ne_zero he,?_⟩
  funext y
  change z⁻¹ * S.read y (V.orthogonalProjection w) = _
  have hm := hz y
  change 1 * S.read y (V.orthogonalProjection w) = _ at hm
  rw [one_mul] at hm
  rw [hm,inv_mul_cancel_left₀ he]

end Laughlin.Transport.Assembly
