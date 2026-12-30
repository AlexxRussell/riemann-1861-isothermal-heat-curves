module

public import Heat.Flows.ShearMotionGenerators

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable (R : Motion) (h : LineChart B r s A vertical W V)

include h in
theorem straighten (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hn : ∀ x ∈ B, ¬ Depends r (speed r) x)
    (hu : Snapshot.System B I r s u) (hi : IsPreconnected I) (he : B.Nonempty) :
    ∃ (R : Motion) (a b : ℝ → ℝ),
      Directed (R.act ⁻¹' B) (r ∘ R.act) (s ∘ R.act) A W V a b ∧
      Snapshot.System (R.act ⁻¹' B) I (r ∘ R.act) (s ∘ R.act) (fun t => u t ∘ R.act) := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨v,hv⟩ := (Vertical.alternatives h ho hu hi hx).resolve_left (hn _ hx)
  obtain ⟨w,hw,hp⟩ := hv.unit
  obtain ⟨M,hM,hq⟩ := Motion.send_unit (v := Motion.north) (by simp [Motion.north]) hw
  let R : Motion := ⟨M,0,hM⟩
  obtain ⟨a,b,hab⟩ := transport R h ho hn hu.conn hp hq
  exact ⟨R,a,b,hab,R.system hu⟩

end Directed

end Spatial
end Moving
end Heat.Flows
