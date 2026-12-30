module

public import Heat.Flows.TranslationLawFibres

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.RadialModes
open Quadratic Bivariate FiniteHeat
open scoped ContDiff

variable {B U D : Set Point} {p x y : Point} {ρ : ℝ} {a b f g r s : Scalar}
  {I : Set ℝ} {u v : ℝ → Scalar} {E : Point → Point → Prop} {R : Motion}

namespace Same
variable (h : Same B a b f g)
include h

lemma basic {V : Type*} {w : Point → V} (he : basicOnArcs a b B w) :
    basicOnArcs f g B w := by
  intro x hx
  change basicOn (arc f g B x) w
  rw [← h.components Subset.rfl hx]
  exact he x hx

lemma full (he : basicOnFibres a b B r) : basicOnFibres f g B r :=
  fun _ hx _ hy hv => he _ hx _ hy ((h.pair hx hy).mpr hv)

theorem system (hc : Snapshot.Chart B f g) (hs : Snapshot.System B I a b u) :
    Snapshot.System B I f g u :=
  ⟨hc,hs.conn,hs.time,hs.heat,fun _ ht => h.basic (hs.basic _ ht),hs.spans⟩

theorem realizes (hc : Snapshot.Chart B f g) (hs : Realizes B a b u) :
    Realizes B f g u := by
  intro I hi hn
  obtain ⟨hu,hf⟩ := hs I hi hn
  exact ⟨h.system hc hu,fun _ ht => h.full (hf _ ht)⟩

end Same

end TranslationODE
end Heat.Flows
