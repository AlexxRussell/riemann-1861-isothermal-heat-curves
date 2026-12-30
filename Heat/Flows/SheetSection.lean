module

public import Heat.Flows.SheetRows
public import Heat.Flows.AnalyticProfile
public import Heat.Helmholtz.Proportional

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

/-- A pair of analytic labels on one or more sheets. Equality of the
labels there must imply the prescribed identification. -/
structure Frame (B : Set Point) (E : Point → Point → Prop) (a b : Scalar) where
  U : Set Point
  op : IsOpen U
  sub : U ⊆ B
  left : AnalyticOnNhd ℝ a U
  right : AnalyticOnNhd ℝ b U
  common : ∀ x ∈ U, ∀ y ∈ U, pair a b x = pair a b y → E x y

structure Branch (D : Frame B E a b) (p : Labels) where
  lift : Labels → Point
  mem : lift p ∈ D.U
  reg : regular a b (lift p)
  ana : AnalyticAt ℝ lift p
  sec : ∀ᶠ q in 𝓝 p, pair a b (lift q) = q

variable {D : Frame B E a b}

theorem section_at (hx : x ∈ D.U) (hr : regular a b x) (he : pair a b x = p) :
    ∃ L : Branch D p, L.lift p = x := by
  obtain ⟨σ,hσ,ha,hq⟩ := analytic_section (D.left x hx) (D.right x hx) hr
  rw [he] at hσ ha hq
  exact ⟨⟨σ,hσ.symm ▸ hx,hσ.symm ▸ hr,ha,hq⟩,hσ⟩

namespace Branch

variable (L : Branch D p)

lemma near : ∀ᶠ q in 𝓝 p, L.lift q ∈ D.U :=
  L.ana.continuousAt.eventually (D.op.mem_nhds L.mem)

def along (v : core ho E) := extend B v ∘ L.lift

lemma analytic (v : core ho E) : AnalyticAt ℝ (L.along v) p :=
  ((core_stable v).spatial.1 _ (D.sub L.mem)).comp L.ana

def expr (v : core ho E) := Bivariate.atPoint (L.analytic v)

lemma factor (v : core ho E) (hx : x ∈ D.U) (he : pair a b x = p) :
    extend B v =ᶠ[𝓝 x] (L.along v ∘ pair a b) := by
  have ht : Tendsto (pair a b) (𝓝 x) (𝓝 p) := by
    rw [←he]
    exact pair_continuous (D.left _ hx).continuousAt (D.right _ hx).continuousAt
  filter_upwards [D.op.mem_nhds hx,ht.eventually L.near,ht.eventually L.sec] with z hz hq h
  exact (core_stable v).spatial.2 _ (D.sub hz) _ (D.sub hq) (D.common _ hz _ hq h.symm)

lemma zero (hc : IsPreconnected B) (v : core ho E) (hz : L.expr v = 0) : v = 0 := by
  have hh := (Bivariate.zero_iff (L.analytic v)).mp hz
  have he := L.sec.self_of_nhds
  have ht : Tendsto (pair a b) (𝓝 (L.lift p)) (𝓝 p) := by
    conv_rhs => rw [←he]
    exact pair_continuous (D.left _ L.mem).continuousAt (D.right _ L.mem).continuousAt
  have h0 : extend B v =ᶠ[𝓝 (L.lift p)] fun _ => 0 :=
    (L.factor v L.mem he).trans (ht.eventually hh)
  have h := (core_stable v).spatial.1.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc (D.sub L.mem) h0
  apply Subtype.ext
  funext y
  exact (extend_mem v.val y.property).symm.trans (h y.property)

def model (ho : IsOpen B) (hc : IsPreconnected B) : Model (core ho E) p where
  expr := L.expr
  add := by
    intro v w
    apply Subtype.ext
    change ((extend B (v.val+w.val) ∘ L.lift : Labels → ℝ) : Germ (𝓝 p) ℝ) = _
    rw [map_add]
    rfl
  scale := by
    intro c v
    apply Subtype.ext
    change ((extend B (c • v.val) ∘ L.lift : Labels → ℝ) : Germ (𝓝 p) ℝ) = _
    rw [map_smul]
    rfl
  separates := L.zero hc

end Branch

end TwoSheet
end Heat.Flows
