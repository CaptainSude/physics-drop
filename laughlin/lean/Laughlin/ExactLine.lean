import Laughlin.ExactGround

/-! # Pointwise uniqueness of the zero line in a fixed number sector -/
noncomputable section
namespace Laughlin.Transport.Assembly
open Chart MeasureTheory Sphere Orbital Finset Dynamics
open scoped RealInnerProductSpace
variable {E α β X Θ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype α] [Zero α] [Fintype β] [Zero β]
  [MeasurableSpace X] [MeasurableSpace Θ]
  {μ : Measure X} {d : X → X → ℝ} {ν : Measure Θ} {R : Angle ν}
  {B : Axes μ d R} {a : X} {K t ℓ r : ℝ} {n m : ℕ} {z v : ℝ → Config 2}
  {A : Motion E} {V : Submodule ℝ E} {J : Op E}


namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J (n+2) m)
variable (h : V ≠ ⊥) (x : Config m)
variable (H : Single M.T K)
include H in
theorem span {w u : E} (hd : Function.Injective x)
    (hw : w ∈ V) (hz : M.H x w = 0) (hn : ‖w‖ = 1)
    (hu : u ∈ V) (he : M.H x u = 0) :
    ∃ a b : ℝ, u = a • w + b • J w := by
  have h₀ : V ≠ ⊥ := fun hv ↦
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) (by rwa [hv,Submodule.mem_bot] at hw)
  have hf (v : E) (hv : v ∈ V) (hp : M.H x v = 0) : Ordinary x (read (M.basis h₀) 1 v) := by
    have hy := (M.null H x _).mp hp
    rw [M.raw h₀ v hv]
    exact M.Z.constraints M.columns M.G.forget rfl hy.1 (fun i ↦ hy.2 i (mem_univ _)) M.W.phase
  obtain ⟨c,hc,hc'⟩ := calibration hw hn hd (hf _ hw hz)
  have hi (y) : read (M.basis h₀) c (J w) y = Complex.I * wave x y :=
    (complex (M.basis h₀) c ⟨w,hw⟩ y).trans (by rw [hc'])
  have hh := scaled (hf _ hu he) c
  obtain ⟨s,hs,_⟩ := point_line hd hh.1 hh.2
  refine ⟨s.re,s.im,Assembly.faithful (M.basis h₀) hc hu (V.add_mem (V.smul_mem _ hw)
    (V.smul_mem _ (M.stable _ hw))) ?_⟩
  funext y
  rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hs,hc',hi,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im]

end Medium
end Laughlin.Transport.Assembly
