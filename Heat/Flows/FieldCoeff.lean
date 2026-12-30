module

public import Heat.Flows.FieldNext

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

variable {F H : Family} {G J : Poly p} {t : ℝ}


lemma Presented.coeff (h : Presented p F G) (i : ℕ) :
    (G.coeff i).val = ((fun q => (F q).coeff i) : Germ (𝓝 p) ℝ) := by
  induction h generalizing i with
  | @lift f hf =>
    by_cases hi : i = 0
    · subst i
      simp only [coeff_C_zero]
      rfl
    simp only [coeff_C,hi,↓reduceIte]
    rfl
  | var =>
    by_cases hi : i = 1
    · subst i
      simp only [coeff_X_one]
      rfl
    simp only [coeff_X,hi,↓reduceIte]
    rfl
  | add _ _ ha hb =>
    simp only [Pi.add_apply,coeff_add,Subring.coe_add,ha,hb]
    rfl
  | @mul F H G J _ _ ha hb =>
    let φ : (Labels → ℝ) →+* Germ (𝓝 p) ℝ := Germ.coeRingHom _
    let s := Finset.antidiagonal i
    let u (k : ℕ × ℕ) (q : Labels) := (F q).coeff k.1 * (H q).coeff k.2
    have he : (fun q => ((F*H) q).coeff i) = ∑ k ∈ s, u k := by
      funext q
      rw [Finset.sum_apply,Pi.mul_apply,coeff_mul]
    rw [he]
    change (germs p).subtype _ = φ _
    rw [coeff_mul,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul]
    change (G.coeff k.1).val * (J.coeff k.2).val = _
    rw [ha,hb]
    rfl
  | congr _ he ih =>
    rw [ih]
    exact Germ.coe_eq.mpr (he.mono fun _ e => congrArg (fun a : P => a.coeff i) e)

lemma Presented.unique (h : Presented p F G) (k : Presented p F J) : G = J := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  exact Subtype.ext ((h.coeff i).trans (k.coeff i).symm)

end Field
end Spectral
end Heat.Flows
