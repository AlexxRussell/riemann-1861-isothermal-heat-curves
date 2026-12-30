module

public import Heat.Flows.SpectralShort
public import Mathlib.RingTheory.Derivation.MapCoeffs

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


abbrev Poly (p : Labels) := Polynomial (germs p)
abbrev Family := Labels → P

@[instance_reducible] def derivativeRing (v p : Labels) : Differential (germs p) := by
  let e : germs p →+ germs p := ⟨⟨diff v,diff_zero v⟩,diff_add v⟩
  refine ⟨Derivation.mk' e.toIntLinearMap ?_⟩
  intro a b
  change diff v (a*b) = a * diff v b + b * diff v a
  rw [diff_mul]
  ring

def D (v : Labels) : Derivation ℤ (Poly p) (Poly p) :=
  let _ := derivativeRing v p
  Differential.mapCoeffs

lemma D_coeff (G : Poly p) (j : ℕ) : (D v G).coeff j = diff v (G.coeff j) := rfl

@[simp] lemma D_C (a : germs p) : D v (C a) = C (diff v a) := by
  let _ := derivativeRing v p
  exact Differential.mapCoeffs_C a

@[simp] lemma D_X : D v (Polynomial.X : Poly p) = 0 := by
  let _ := derivativeRing v p
  exact Differential.mapCoeffs_X

lemma D_mul (G H : Poly p) : D v (G * H) = D v G * H + G * D v H := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm H]

lemma D_comm (u v : Labels) (G : Poly p) : D u (D v G) = D v (D u G) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  exact comm u v (G.coeff i)

/-- A presentation uses one polynomial with analytic germ coefficients.
There is no common radius requirement for an infinite family of such sections. -/
inductive Presented (p : Labels) : Family → Poly p → Prop
  | lift {f : Labels → ℝ} (h : AnalyticAt ℝ f p) :
      Presented p (fun q => C (f q)) (C (Bivariate.atPoint h))
  | var : Presented p (fun _ => Polynomial.X) Polynomial.X
  | add {F H G J} (h : Presented p F G) (k : Presented p H J) :
      Presented p (F + H) (G + J)
  | mul {F H G J} (h : Presented p F G) (k : Presented p H J) :
      Presented p (F * H) (G * J)
  | congr {F H G} (h : Presented p F G) (he : F =ᶠ[𝓝 p] H) : Presented p H G

end Field
end Spectral
end Heat.Flows
