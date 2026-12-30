module

public import Heat.Flows.SheetSymbol

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat Thermal Heat.Helmholtz Heat.Helmholtz.Fiber
variable {B : Set Point} {a b : Scalar} {E : Point → Point → Prop} {x y : Point} {ho : IsOpen B}

namespace Branch

variable {D : Frame B E a b} (L : Branch D p)

lemma rebase : ∀ᶠ q in 𝓝 p, ∃ K : Branch D q, K.lift = L.lift := by
  have hr : ∀ᶠ x in 𝓝 (L.lift p), regular a b x :=
    (anaTangent (D.left _ L.mem) (D.right _ L.mem)).continuousAt.eventually_ne L.reg
  filter_upwards [L.near,L.ana.continuousAt.eventually hr,L.ana.eventually_analyticAt,
    eventually_eventually_nhds.mpr L.sec] with q hm hr ha hs
  exact ⟨⟨L.lift,hm,hr,ha,hs⟩,rfl⟩

theorem two (M : Branch D p) (hc : IsPreconnected B) (h : proportional B E a b)
    (hv : gram a b (L.lift p) ≠ gram a b (M.lift p))
    (v : core ho E) (hn : generator ho E v ≠ 0) :
    Nonempty (Fields.Observation (generator ho E) 2) := by
  have cont (K : Branch D p) : ContinuousAt (gram a b ∘ K.lift) p :=
    ((anaGram (D.left _ K.mem) (D.right _ K.mem)).comp K.ana).continuousAt
  have hd : ∀ᶠ q in 𝓝 p, gram a b (L.lift q) ≠ gram a b (M.lift q) :=
    ((cont L).sub (cont M)).eventually_ne (sub_ne_zero.mpr hv) |>.mono fun _ hq =>
      sub_ne_zero.mp hq
  by_contra he
  apply hn
  apply L.zero hc
  apply (Bivariate.zero_iff (L.analytic _)).mpr
  filter_upwards [L.rebase,M.rebase,hd] with q hL hM hq
  obtain ⟨L',hl⟩ := hL
  obtain ⟨M',hm⟩ := hM
  by_contra hw
  apply he
  refine L'.two_at M' hc h ?_ v ?_
  · rw [hl,hm]
    exact hq
  change extend B (generator ho E v).val (L'.lift q) ≠ 0
  rw [hl]
  exact hw

end Branch
end TwoSheet
end Heat.Flows
