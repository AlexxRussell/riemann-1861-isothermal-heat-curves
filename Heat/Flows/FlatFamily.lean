module

public import Heat.Flows.FlatUniform
public import Heat.Flows.ReducedGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Heat.Helmholtz
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

variable {t : ℝ} {C : Labels → Array4} {v : State} {d : Point} {M N : Law}


def RegularSymbol (A H : Labels → Point) (W V : Labels → Labels) (p : Labels) :=
  let D := (normalized H V).coeff p
  let L := (evolution A W (normalized H V)).coeff p
  IsUnit (D.resultant L.a L.b)

def Family (a b : Scalar) (x : Point) (U : Set Point) (M N : Law) :=
  ∀ t : ℝ, ∃ C : Labels → Array4, C (pair a b x) 1 3 = evaluate _ (N.coeff (pair a b x)).b ∧
    C (pair a b x) 2 3 = -evaluate _ (N.coeff (pair a b x)).a ∧
    ∀ v : State, ∃ F : Labels → ℝ, Encodes C F (pair a b x) v ∧
      (∀ z ∈ pair a b '' U, Equations M N t F z) ∧ AnalyticOnNhd ℝ F (pair a b '' U) ∧
      EigenOn U (F ∘ pair a b) t

theorem family (h : LineChart B a b A H W V) (hx : x ∈ B)
    (ha : AnalyticAt ℝ A (pair a b x)) (hh : AnalyticAt ℝ H (pair a b x))
    (hw : AnalyticAt ℝ W (pair a b x)) (hv : AnalyticAt ℝ V (pair a b x))
    (hn : H (pair a b x) 2 ≠ 0) (hq : RegularSymbol A H W V (pair a b x))
    (hf : flat (remainder A H W V (pair a b x))) :
    ∃ U ⊆ B, IsOpen U ∧ IsPreconnected U ∧ x ∈ U ∧
      Family a b x U (normalized H V) (evolution A W (normalized H V)) := by
  have hd := analytic_normalized hh hv hn
  obtain ⟨T,ht,_,hp⟩ := uniform hd (analytic_evolution ha hw hd) hq hf
  have hc := (labels h hx).continuousAt
  have he := (analyticAt_pi_iff.mp hh 2).continuousAt.eventually_ne hn
  obtain ⟨U,ho,hu,hx',hs⟩ := neighborhood_ball ((h.dom.eventually_mem hx).and
    (hc.eventually (he.and (show ∀ᶠ z in 𝓝 (pair a b x), z ∈ T from ht))))
  have sub : U ⊆ B := fun _ hz => (hs _ hz).1
  refine ⟨U,sub,ho,hu,hx',?_⟩
  intro t
  obtain ⟨C,ha,hb,hw⟩ := hp t
  refine ⟨C,ha,hb,?_⟩
  intro v
  obtain ⟨F,he,hf⟩ := hw v
  have hv := scalar_eigen (F := F) h sub (fun _ hz => (hs _ hz).2.1)
    (t := t) (fun _ hz => hf _ (hs _ hz).2.2)
  refine ⟨F,he,?_,scalar_analytic h ho sub hv,hv⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hf _ (hs _ hy).2.2

end Flat
end Reduced
end Heat.Flows
