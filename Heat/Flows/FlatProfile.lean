module

public import Heat.Flows.FlatSections
public import Heat.Flows.FlatRowAction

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

variable {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}
    {M N : Law} {w : Labels → State}


structure Equations (M N : Law) (t : ℝ) (F : Labels → ℝ) (q : Labels) : Prop where
  smooth : ∀ k : ℕ, ContDiffAt ℝ k F q
  transverse : M.eval F q + step e₂ (step e₂ F) q = 0
  eigen : N.eval F q = t * F q

def Encodes (A : Labels → Array4) (F : Labels → ℝ) (q : Labels) (v : State) : Prop :=
  F q = v 0 ∧ step e₁ F q = v 1 ∧ step e₂ F q = v 2 ∧
  step e₁ (step e₁ F) q = toLin (A q) v 1 ∧ step e₁ (step e₂ F) q = toLin (A q) v 2

lemma step_eq {F G : Labels → ℝ} (h : F =ᶠ[𝓝 q] G) (d : Labels) : step d F q = step d G q := by
  rw [step,step,h.fderiv_eq]

lemma profile (h : ∀ᶠ z in 𝓝 q, Carried A B w z ∧ Fits A B M N t z) :
    Encodes A (slot w 0) q (w q) ∧ Equations M N t (slot w 0) q := by
  have hx : step e₁ (slot w 0) =ᶠ[𝓝 q] slot w 1 :=
    h.mono fun _ hz => (hz.1.x 0).trans (hz.2.first _)
  have hy : step e₂ (slot w 0) =ᶠ[𝓝 q] slot w 2 :=
    h.mono fun _ hz => (hz.1.y 0).trans (hz.2.second _)
  obtain ⟨hw,hf⟩ := h.self_of_nhds
  have hxx := (step_eq hx e₁).trans (hw.x 1)
  have hxy := (step_eq hy e₁).trans (hw.x 2)
  have hyy := (step_eq hy e₂).trans (hw.y 2)
  refine ⟨⟨rfl,hx.self_of_nhds,hy.self_of_nhds,hxx,hxy⟩,hw.smooth 0,?_,?_⟩
  · rw [Law.eval,hxx,hxy,hyy,hx.self_of_nhds,hy.self_of_nhds]
    exact hf.transverse _
  rw [Law.eval,hxx,hxy,hx.self_of_nhds,hy.self_of_nhds]
  exact hf.eigen _

theorem realize (ha : Represents A S.horizontal) (hb : Represents B S.vertical)
    (hm : Analytic M p) (hn : Analytic N p) (hs : S.Normal (M.coeff p) (N.coeff p) t)
    (h : S.parallel) :
    ∃ U ∈ 𝓝 p, IsOpen U ∧ ∀ v : State, ∃ F : Labels → ℝ, Encodes A F p v ∧
       ∀ z ∈ U, Equations M N t F z := by
  obtain ⟨U,hp,ho,hu⟩ := parallel_sections ha hb h
  obtain ⟨V,hs',hv,hp'⟩ := mem_nhds_iff.mp (fits_near ha hb hm hn hs)
  refine ⟨U ∩ V,inter_mem hp (hv.mem_nhds hp'),ho.inter hv,?_⟩
  intro v
  obtain ⟨w,hw,hc,_⟩ := hu v
  have hh (z) (hz : z ∈ U ∩ V) := profile (w := w) (A := A) (B := B) (M := M) (N := N)
    (t := t) (q := z) (((ho.inter hv).eventually_mem hz).mono
      fun y hy => ⟨hc y hy.1,hs' hy.2⟩)
  refine ⟨slot w 0,?_,fun z hz => (hh z hz).2⟩
  rw [← hw]
  exact (hh p ⟨mem_of_mem_nhds hp,hp'⟩).1

end Flat
end Reduced
end Heat.Flows
