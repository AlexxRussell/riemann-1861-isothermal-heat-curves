module

public import Heat.Flows.FlatWitness
public import Heat.Flows.ReducedCyclic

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


lemma shrink (h : LineChart B a b A H W V) (hu : IsOpen U) (hs : U ⊆ B) :
    LineChart U a b A H W V :=
  ⟨hu,fun _ hz => h.first _ (hs hz),fun _ hz => h.second _ (hs hz),
    fun _ hz => h.reg _ (hs hz),fun _ hz => h.image _ (hs hz),
    fun _ hz => h.varies _ (hz.trans hs)⟩

lemma Family.shrink (h : Family a b x B M N) (hs : U ⊆ B) : Family a b x U M N := by
  intro t
  obtain ⟨C,h₁,h₂,hv⟩ := h t
  refine ⟨C,h₁,h₂,?_⟩
  intro v
  obtain ⟨F,he,hu,hf,hg⟩ := hv v
  exact ⟨F,he,fun _ hz => hu _ (image_mono hs hz),fun _ hz => hf _ (image_mono hs hz),
    hg.1.mono hs,fun _ hz => hg.2 _ (hs hz)⟩

def Rich (B : Set Point) (a b : Scalar) (x : Point) :=
  ∃ U ⊆ B, IsOpen U ∧ x ∈ U ∧
    ∀ T ⊆ U, ∀ ht : IsOpen T, IsPreconnected T → x ∈ T →
    ∀ E, Six.Pencil.Fits T a b E →
      ExactlyFour ht E ∧ (∃ H, Cyclic.Witness T E x 2 roots (by decide) H) ∧
      ∀ I : Set ℝ, ∀ hi : IsOpen I, I.Nonempty → ¬ FiniteDimensional ℝ (Fields.space ht hi E)

/-- No sign assumption on the transverse symbol. Nonproportionality
holds automatically in the indefinite case. -/
theorem rich (h : LineChart B a b A H W V) (hx : x ∈ B)
    (ha : AnalyticAt ℝ A (pair a b x)) (hh : AnalyticAt ℝ H (pair a b x))
    (hw : AnalyticAt ℝ W (pair a b x)) (hv : AnalyticAt ℝ V (pair a b x))
    (hn : H (pair a b x) 2 ≠ 0)
    (he : ¬ ∃ k : ℝ, gram a b x = k • H (pair a b x))
    (hf : flat (remainder A H W V (pair a b x))) : Rich B a b x := by
  have hd := analytic_normalized hh hv hn
  have hl := analytic_evolution ha hw hd
  have hq := regular_symbol h hx hd hl hn he
  have h₁ := h.first _ hx
  have h₂ := h.second _ hx
  have hr := h.reg _ hx
  obtain ⟨U,hs,hu,_,hx',ht⟩ := family h hx ha hh hw hv hn hq hf
  refine ⟨U,hs,hu,hx',?_⟩
  intro T hb ho hc hx'' E he'
  have hf' := ht.shrink hb
  have hn' := (analyticAt_pi_iff.mp hh 2).continuousAt.eventually_ne hn
  exact ⟨hf'.four (shrink h ho (hb.trans hs)) hx'' hc hn' hd hl hq he',
    hf'.witness ho hx'' h₁ h₂ hr he',fun _ hi ht => hf'.infinite ho hi ht hx'' h₁ h₂ hr he'⟩

end Flat
end Reduced
end Heat.Flows
