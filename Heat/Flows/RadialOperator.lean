module

public import Heat.Flows.RadialBasis

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace RadialModes
variable {κ μ ν η α β δ A₀ B₀ : ℝ} {l m n : ℝ → ℝ}

def op (κ μ : ℝ) (f : ℝ → ℝ) (s : ℝ) :=
  radial (fun x => κ/x) f s + μ/s^2 * f s

def realPart (κ μ α β : ℝ) := α*(α+κ-1)-β^2+μ
def imagPart (κ α β : ℝ) := (2*α+κ-1)*β

lemma action (hs : 0 < s) (κ μ α β A₀ B₀ : ℝ) :
    op κ μ (basis α β A₀ B₀) s =
      basis α β (realPart κ μ α β*A₀ + imagPart κ α β*B₀)
        (realPart κ μ α β*B₀ - imagPart κ α β*A₀) s / s^2 := by
  rw [op,radial,second hs,(diff hs α β A₀ B₀).deriv]
  unfold basis realPart imagPart
  field_simp
  ring

lemma kernel (hs : 0 < s) (hre : realPart κ μ α β = 0) (him : imagPart κ α β = 0) :
    op κ μ (basis α β 1 0) s = 0 := by
  rw [action hs,hre,him]
  simp [basis]

lemma raise (hs : 0 < s) (α β A₀ B₀ : ℝ) :
    basis (α+2) β A₀ B₀ s / s^2 = basis α β A₀ B₀ s := by
  unfold basis
  rw [add_mul,two_mul,Real.exp_add,Real.exp_add,Real.exp_log hs]
  field_simp

lemma inverse (hs : 0 < s) (hre : realPart κ μ (α+2) β*A₀ + imagPart κ (α+2) β*B₀ = 1)
    (him : realPart κ μ (α+2) β*B₀ - imagPart κ (α+2) β*A₀ = 0) :
    op κ μ (basis (α+2) β A₀ B₀) s = basis α β 1 0 s := by
  rw [action hs,hre,him,raise hs]

end RadialModes
end Transnormal
end Heat.Flows
