module

public import Heat.Flows.ConnectionFlat
public import Heat.Flows.ReducedLaw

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


def disc (M N : Law) (p : Labels) := N.a p^2 - N.a p*N.b p*M.b p + M.a p*N.b p^2

def lift (f : Labels → ℝ) : Family := fun q => Polynomial.C (f q)

def build (M N : Law) : Pair Family :=
  ⟨lift M.a,lift M.b,lift M.c,lift M.d,lift N.a,lift N.b,lift N.c,lift N.d,
    lift (disc M N)⁻¹,fun _ => Polynomial.X⟩

def germ (M N : Law) (p : Labels) : Pair (Poly p) :=
  ⟨Polynomial.C (M.coeff p).a,Polynomial.C (M.coeff p).b,
    Polynomial.C (M.coeff p).c,Polynomial.C (M.coeff p).d,
    Polynomial.C (N.coeff p).a,Polynomial.C (N.coeff p).b,
    Polynomial.C (N.coeff p).c,Polynomial.C (N.coeff p).d,
    Polynomial.C (atGerm (disc M N)⁻¹ p),Polynomial.X⟩

structure Regular (M N : Law) (p : Labels) : Prop where
  first : Analytic M p
  second : Analytic N p
  ne : disc M N p ≠ 0

lemma analytic_disc (hm : Analytic M p) (hn : Analytic N p) : AnalyticAt ℝ (disc M N) p :=
  ((hn.a.pow 2).sub ((hn.a.mul hn.b).mul hm.b)).add (hm.a.mul (hn.b.pow 2))

lemma Regular.near (h : Regular M N p) : ∀ᶠ q in 𝓝 p, Regular M N q := by
  filter_upwards [h.first.near,h.second.near,
    (analytic_disc h.first h.second).continuousAt.eventually_ne h.ne] with q hm hn he
  exact ⟨hm,hn,he⟩

lemma lift_germ (h : AnalyticAt ℝ F p) : Presented p (lift F) (Polynomial.C (atGerm F p)) := by
  rw [germ_eq h]
  exact .lift h

lemma Regular.inverse (h : Regular M N p) : AnalyticAt ℝ (disc M N)⁻¹ p :=
  (analytic_disc h.first h.second).inv h.ne

lemma Regular.represents (h : Regular M N p) : Represents p (build M N) (germ M N p) :=
  ⟨lift_germ h.first.a,lift_germ h.first.b,lift_germ h.first.c,lift_germ h.first.d,
    lift_germ h.second.a,lift_germ h.second.b,lift_germ h.second.c,lift_germ h.second.d,
    lift_germ h.inverse,.var⟩


end Connection
end Field
end Spectral
end Heat.Flows
