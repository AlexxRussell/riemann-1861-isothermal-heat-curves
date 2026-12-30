module

public import Heat.Flows.LocalMotionPullback
public import Heat.Flows.RadialRealize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic.Motion
open Heat.Helmholtz
open scoped ContDiff

variable (R : Motion) {B U : Set Point} {f g : Scalar} {x : Point}
    {I : Set ℝ} {u : ℝ → Scalar}

open FiniteHeat
variable {D : Set Point} {E : Point → Point → Prop}

open Transnormal.RadialModes

theorem realizes (hd : R.act ⁻¹' B = D) (h : Realizes B f g u) :
    Realizes D (f ∘ R.act) (g ∘ R.act) (fun t => u t ∘ R.act) := by
  subst D
  intro I hi hn
  obtain ⟨hu,hf⟩ := h I hi hn
  exact ⟨R.system hu,fun _ ht _ hx _ hy he => hf _ ht _ hx _ hy he⟩

theorem restores (hd : R.act ⁻¹' B = D) (h : Realizes D (f ∘ R.act) (g ∘ R.act) u) :
    Realizes B f g (fun t => u t ∘ R.rev.act) := by
  have hh := R.rev.realizes (R.inverse_image hd) h
  simpa only [Function.comp_def,R.act_rev] using hh

end Quadratic.Motion
end Heat.Flows
