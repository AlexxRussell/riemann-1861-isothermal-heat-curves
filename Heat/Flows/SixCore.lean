module

public import Heat.Flows.SixStable

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}

variable {B : Set Point} {a b u : Scalar} {x : Point}

variable {E : Point → Point → Prop} {I : Set ℝ} {t : ℝ} {w : ℝ → Scalar}
open Snapshot


/-- The relation of identified points can be intermediate between
connected arcs and whole fibres. No assumption on the shape of the
label image or the number of components in any fibre is needed. -/
structure Fits (B : Set Point) (a b : Scalar) (E : Point → Point → Prop) : Prop where
  lower : ∀ x ∈ B, ∀ y ∈ B, arcs B a b x y → E x y
  upper : ∀ x ∈ B, ∀ y ∈ B, E x y → fibres a b x y

theorem Fits.arc : Fits B a b (arcs B a b) := ⟨fun _ _ _ _ he => he,fibre_includes⟩
theorem Fits.full : Fits B a b (fibres a b) := ⟨fibre_includes,fun _ _ _ _ he => he⟩

theorem range (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    (he : Fits B a b E) :
    LinearMap.range (m.family B a b) = core h.dom E := by
  obtain ⟨x,hx⟩ := hc.nonempty
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    refine ⟨m.poly v ∘ pair a b,?_,rfl⟩
    have hs := m.stable_family hr h v
    exact fun n => ⟨(hs n).1,fun y hy z hz hyz => (hs n).2 y hy z hz (he.upper y hy z hz hyz)⟩
  rintro _ ⟨f,hf,rfl⟩
  have hs := hf.includes he.lower
  obtain ⟨v,hv⟩ := m.polynomial hr h hc.isPreconnected hx hs.spatial.1
    (arcs_iff.mp hs.spatial.2) (arcs_iff.mp hs.lap.spatial.2)
    (arcs_iff.mp hs.lap.lap.spatial.2)
  exact ⟨v,funext fun y => (hv y.property).symm⟩

def coordinates (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    (he : Fits B a b E) : core h.dom E ≃ₗ[ℝ] Coeff 6 :=
  ((LinearEquiv.ofInjective _ (m.injective hr h.dom hc.nonempty.choose_spec
    (h.first _ hc.nonempty.choose_spec) (h.second _ hc.nonempty.choose_spec)
    (h.reg _ hc.nonempty.choose_spec))).trans (LinearEquiv.ofEq _ _ (m.range hr h hc he))).symm

theorem dimension (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    (he : Fits B a b E) (hi : IsOpen I) (hj : IsConnected I) :
    Dimension B I (solves B E I) 6 := by
  let e := m.coordinates hr h hc he
  let : FiniteDimensional ℝ (core h.dom E) := e.symm.finiteDimensional
  have ht := FiniteHeat.dimension h.dom E hi hj.isPreconnected hj.nonempty
  rwa [e.finrank_eq,show Module.finrank ℝ (Coeff 6) = 6 from Module.finrank_fin_fun ℝ] at ht

end Pencil
end Six
end Heat.Flows
