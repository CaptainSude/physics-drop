import Laughlin.FockNonempty

/-! # The fields, number operator and unpinned Hamiltonian at one flux -/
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

/-- All particle counts share a single Fock representation. The target
count is n and the flux is 3(n−1)+m. -/
structure Medium (α : Type) [Fintype α] [Zero α] (B : Axes μ d R) (a : X)
    (V : Submodule ℝ E) (J : Op E) (n m : ℕ) where
  D : Regular B
  T : Orbital.Fields E B a (spinIndex n m)
  L : Encoding T (flux n m)
  Z : Exterior L
  G : Bulk T α
  Q : Grading T V n
  W : Vacuum Q (flux n m)
  imaginary : J = T.J
  rotate : ∀ o (s : ℝ) (U : Rotor s), Nonempty (Rotation T o U)

namespace Medium
variable [IsProbabilityMeasure μ] (M : Medium α B a V J n m)

def C := chart M.D a
def columns : Columns B a M.C := north M.D a

def eval (y : Config n) : V →ₗ[ℝ] ℂ :=
  (M.W.f.comp (contract (M.L.col M.columns) y)).toLinearMap.comp V.subtype

omit [IsProbabilityMeasure μ] in
theorem stable (M : Medium α B a V J n m) (w : E) (hw : w ∈ V) : J w ∈ V := by
  rw [M.imaginary,M.Q.sector,M.Q.imag,(M.Q.sector _).mp hw,map_smul]

theorem phase (y : Config n) (w : V) :
    M.eval y ⟨J w,M.stable w w.property⟩ = Complex.I * M.eval y w := by
  change evaluate M.L M.columns M.W.f (J w) y = _
  rw [show J w = M.T.J w from congrArg (fun D : Op E ↦ D w) M.imaginary]
  exact M.W.imag M.Z M.columns w y

theorem norm (w : V) :
    units (flux n m) n *
      (∫ y, weight M.L M.columns M.W.f w (M.C.coord ∘ y) ∂Tracer.configMeasure μ n) = ‖(w:E)‖^2 :=
  M.W.norm_sq M.Z M.columns M.G.forget ((M.Q.sector _).mp w.property)

theorem faithful (w w' : V) (he : ∀ y, M.eval y w = M.eval y w') : w = w' := by
  have hh (y : Config n) : evaluate M.L M.columns M.W.f ((w:E)-(w':E)) y = 0 := by
    change M.eval y (w-w') = 0
    rw [map_sub,he,sub_self]
  have hn := M.norm (w-w')
  simp [weight,hh] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn.symm))

end Medium
end Laughlin.Transport.Assembly
