module

public import Heat.Flows.ConnectionLaw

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


namespace Connection

open Reduced
variable {M N : Law} {F G : Labels → ℝ}


lemma disc_eq (hm : Analytic M p) (hn : Analytic N p) :
    evaluate p ((M.coeff p).resultant (N.coeff p).a (N.coeff p).b) = disc M N p := by
  simp only [Coeff.resultant,Law.coeff,germ_eq hm.a,germ_eq hm.b,
    germ_eq hn.a,germ_eq hn.b,map_add,map_sub,map_mul,map_pow,evaluate_at,disc]
  ring

lemma regular (hm : Analytic M p) (hn : Analytic N p)
    (h : IsUnit ((M.coeff p).resultant (N.coeff p).a (N.coeff p).b)) : Regular M N p :=
  ⟨hm,hn,(disc_eq hm hn) ▸ (h.map (evaluate p)).ne_zero⟩

lemma Regular.product (h : Regular M N p) :
    atGerm (disc M N)⁻¹ p * ((M.coeff p).resultant (N.coeff p).a (N.coeff p).b) = 1 := by
  simp only [Coeff.resultant,Law.coeff,germ_eq h.inverse,germ_eq h.first.a,germ_eq h.first.b,
    germ_eq h.second.a,germ_eq h.second.b,mul_comm ((Bivariate.atPoint h.second.b)^2)]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (show (fun q => (disc M N q)⁻¹ * disc M N q) =ᶠ[𝓝 p] (fun _ => 1) from
    h.near.mono fun _ H => inv_mul_cancel₀ H.ne)

lemma Regular.good (h : Regular M N p) : (germ M N p).Good := by
  have he := congrArg (Polynomial.C : germs p →+* Poly p) h.product
  simp only [Coeff.resultant,map_mul,map_add,map_sub,map_pow,map_one] at he
  simp only [Pair.Good,Pair.resultant,germ]
  convert he using 1
  ring


end Connection
end Field
end Spectral
end Heat.Flows
