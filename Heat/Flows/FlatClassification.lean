module

public import Heat.Flows.FlatRich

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


lemma finite_from_core (ho : IsOpen B) (hi : IsOpen I)
    (hc : IsPreconnected I) (hn : I.Nonempty) (hf : FiniteDimensional ℝ (core ho E)) :
    FiniteDimensional ℝ (Fields.space ho hi E) ∧
      Module.finrank ℝ (Fields.space ho hi E) = Module.finrank ℝ (core ho E) := by
  classical
  obtain ⟨Z,hZ,hz,he⟩ := dimension ho E hi hc hn
  have hs : Fields.space ho hi E ≤ Z := by
    rintro _ ⟨u,hu,rfl⟩
    exact (he _).mp hu
  have hr : Z ≤ Fields.space ho hi E := by
    intro w hw
    let u : ℝ → Scalar := fun t => if h : t ∈ I then extend B (w ⟨t,h⟩) else 0
    have hv : onDomain B I u = w := by
      funext t x
      change u t x = w t x
      simp only [u,dite_eq_left t.property]
      exact extend_mem _ x.property
    exact ⟨u,(he _).mpr (hv.symm ▸ hw),hv⟩
  rw [le_antisymm hs hr]
  exact ⟨hZ,hz⟩

def InfiniteAt (B : Set Point) (a b : Scalar) (x : Point) :=
  ∃ U ⊆ B, ∃ hu : IsOpen U, IsPreconnected U ∧ x ∈ U ∧
    ¬ FiniteDimensional ℝ (Fields.space hu isOpen_univ (fibres a b))

lemma Rich.infinite (hr : Rich B a b x) : InfiniteAt B a b x := by
  obtain ⟨U,hs,hu,hx,h⟩ := hr
  obtain ⟨T,ht,hc,hx',hh⟩ := neighborhood_ball (hu.eventually_mem hx)
  have sub : T ⊆ U := fun _ hz => hh _ hz
  refine ⟨T,sub.trans hs,ht,hc,hx',?_⟩
  exact (h T sub ht hc hx' _ Six.Pencil.Fits.full).2.2 univ isOpen_univ univ_nonempty

lemma InfiniteAt.flat (h : LineChart B a b A H W V) (ha : AnalyticAt ℝ A (pair a b x))
    (hh : AnalyticAt ℝ H (pair a b x)) (hw : AnalyticAt ℝ W (pair a b x))
    (hv : AnalyticAt ℝ V (pair a b x))
    (hd : (H (pair a b x) 1)^2 < H (pair a b x) 0 * H (pair a b x) 2)
    (hi : InfiniteAt B a b x) : flat (remainder A H W V (pair a b x)) := by
  obtain ⟨U,hs,hu,hc,hx,hf⟩ := hi
  have hp : Patch U U (fibres a b) a b A H W V :=
    ⟨shrink h hu hs,Subset.rfl,Six.Pencil.Fits.full.lower⟩
  by_contra hr
  have hm := hp.definite (mem_image_of_mem (pair a b) hx) hu hc ha hh hw hv hd hr
  exact hf (finite_from_core hu isOpen_univ isPreconnected_univ univ_nonempty hm.1).1

/-- In the definite nonproportional case, an infinite heat space on
one connected patch suffices for exact multiplicity four and minimal
cyclic witnesses on all sufficiently small connected subpatches. -/
theorem classification (h : LineChart B a b A H W V) (hx : x ∈ B)
    (ha : AnalyticAt ℝ A (pair a b x)) (hh : AnalyticAt ℝ H (pair a b x))
    (hw : AnalyticAt ℝ W (pair a b x)) (hv : AnalyticAt ℝ V (pair a b x))
    (hd : (H (pair a b x) 1)^2 < H (pair a b x) 0 * H (pair a b x) 2)
    (he : ¬ ∃ k : ℝ, gram a b x = k • H (pair a b x)) :
    (flat (remainder A H W V (pair a b x)) ↔ InfiniteAt B a b x) ∧
      (InfiniteAt B a b x ↔ Rich B a b x) := by
  have hi := InfiniteAt.flat h ha hh hw hv hd
  have hr := rich h hx ha hh hw hv (last_ne hd) he
  exact ⟨⟨fun hs => (hr hs).infinite,hi⟩,⟨hr ∘ hi,Rich.infinite⟩⟩

end Flat
end Reduced
end Heat.Flows
