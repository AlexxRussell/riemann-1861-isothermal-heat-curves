module

public import Heat.Flows.ObliqueFrozen

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

lemma NearHeat.frozen (h : NearHeat α k l F G₀ p) :
    Frozen (carried α F) p ∧ Frozen (carried α G₀) p :=
  ⟨⟨carried_analytic α h.at_point.first,h.mono fun _ hh => hh.basic⟩,
    ⟨carried_analytic α h.at_point.second,h.mono fun _ hh => hh.next⟩⟩

lemma Frozen.res (hf : Frozen F p) (hg : Frozen G₀ p) : Frozen (residual F G₀) p :=
  ((radius p).sq.mul (hg.sub hf.radial.radial)).sub ((radius p).mul hf.radial)

lemma Frozen.gain_fixed (k l : ℝ) (p : Labels) : Frozen (gain k l) p :=
  ⟨gain_analytic k l p,Eventually.of_forall fun _ => gain_height _ _ _⟩

lemma Frozen.coefficients (hf : Frozen F p) (hg : Frozen G₀ p) (k l : ℝ) :
    Frozen (high k l F G₀) p ∧ Frozen (middle k l F) p ∧ Frozen (low k l F) p := by
  have hr := radius p
  have hl := gain_fixed k l p
  have ht : Frozen (fun q : Labels => q 0 ^ 4) p := by
    simpa only [← pow_mul] using hr.sq.sq
  exact ⟨(hf.res hg).add (hl.mul hf),
    ((num 4).mul hr.sq).mul (((hr.mul hf.radial).add hf).sub (((num 2).mul hl).mul hf)),
    (((num 8).mul ht).mul (hl.sub (num 1))).mul hf⟩

end Oblique
end Circular
end Transnormal
end Heat.Flows
