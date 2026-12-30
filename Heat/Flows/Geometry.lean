module

public import Heat.Ordinary
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

/-! Riemann ranks in a chart with basic drift, such as a pair of Helmholtz modes.
The image of the Gram matrix is identified with the three independent entries
of a symmetric matrix. We use the dimension of its actual affine span. -/

noncomputable section
namespace Heat.Flows
open Matrix

abbrev Scalar := Point → ℝ

def gram (a b : Scalar) (x : Point) : Point :=
  ![gradient a x ⬝ᵥ gradient a x, gradient a x ⬝ᵥ gradient b x,
    gradient b x ⬝ᵥ gradient b x]

def regular (a b : Scalar) (x : Point) : Prop :=
  gradient a x ⨯₃ gradient b x ≠ 0

def fibre (a b : Scalar) (B : Set Point) (x : Point) : Set Point :=
  {y | y ∈ B ∧ a y = a x ∧ b y = b x}

def rankOn (a b : Scalar) (s : Set Point) : ℕ :=
  1 + Module.finrank ℝ (vectorSpan ℝ (gram a b '' s))

def globalRank (a b : Scalar) (B : Set Point) (x : Point) : ℕ :=
  rankOn a b (fibre a b B x)

def arcRank (a b : Scalar) (B : Set Point) (x : Point) : ℕ :=
  rankOn a b (connectedComponentIn (fibre a b B x) x)

theorem self_mem_fibre {B : Set Point} {x : Point} (hx : x ∈ B) (a b : Scalar) :
    x ∈ fibre a b B x := ⟨hx, rfl, rfl⟩

end Heat.Flows
