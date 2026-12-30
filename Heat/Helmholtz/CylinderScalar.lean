module

public import Heat.Helmholtz.CylinderBalance

@[expose] public section

/-! Exact second-order scalar chart for the ordinary part of a fixed-direction triple. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {U B : Set Point} {a b c r : Scalar} {x : Point} {G : ℝ → ℝ}

def Spec.ScalarSystem (s : Spec) (r : Scalar) (G : ℝ → ℝ) (x : Point) :=
  Data s r G x ∧ regular r (s.mode G r) x ∧ s.Drift r G x ∧ s.balance r G x = 0

def Spec.Represents (s : Spec) (a b c r : Scalar) (G : ℝ → ℝ) (x : Point) :=
  s.ScalarSystem r G x ∧ a x = s.left G r x ∧ b x = s.mode G r x ∧ c x = s.right G r x

theorem scalar_iff (ho : IsOpen U) (hs : s.Distinct) :
    (∀ x ∈ U, s.ScalarSystem r G x) ↔
      (∀ x ∈ U, Data s r G x ∧ regular r (s.mode G r) x) ∧
      Triple U (s.left G r) (s.mode G r) (s.right G r) s.μ s.ν s.σ := by
  constructor
  · intro h
    have ht := fun x hx => (h x hx).1
    have hr := fun x hx => (h x hx).2.1
    refine ⟨fun x hx => ⟨ht _ hx,hr _ hx⟩,(laws_iff ho hs ht hr).mpr ?_⟩
    intro x hx
    have he := (ho.eventually_mem hx).mono fun _ hy => (h _ hy).2.2.1
    exact ⟨(h x hx).2.2.1,((ht x hx).balance_iff he).mp (h x hx).2.2.2⟩
  rintro ⟨h,ht⟩
  have he := (laws_iff ho hs (fun x hx => (h x hx).1) (fun x hx => (h x hx).2)).mp ht
  intro x hx
  refine ⟨(h x hx).1,(h x hx).2,(he x hx).1,?_⟩
  exact ((h x hx).1.balance_iff ((ho.eventually_mem hx).mono fun _ hy => (he _ hy).1)).mpr (he x hx).2

theorem Region.scalar (h : Region s B U a b c G) :
    Generic U (s.Represents a b c (shear a b s.k) G) := by
  apply h.dense.imp
  intro x hx ho
  obtain ⟨hd,hr,he,hw⟩ := h.laws hx ho
  have hs : ∀ᶠ y in 𝓝 x, s.Drift (shear a b s.k) G y := by
    filter_upwards [h.patch.eventually_mem hx,hd.near] with y hy hy'
    exact (h.laws hy hy'.ordinary).2.2.1
  exact ⟨⟨hd,hr,he,(hd.balance_iff hs).mpr hw⟩,h.recovers hx ho⟩

def Spec.Refined (s : Spec) (B : Set Point) (a b c : Scalar) :=
  ∀ U : Set Point, IsOpen U → IsPreconnected U → U ⊆ B → (∀ x ∈ U, regular a b x) →
    ∃ G, s.Profile U a b c G ∧ Generic U (s.Represents a b c (shear a b s.k) G)

theorem refine_chart (h : Triple B a b c s.μ s.ν s.σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : ¬ Constant B c) (ha : Active B a c) (he : s.OnRegions B a b c) :
    s.Refined B a b c := by
  intro U hu ht hs hr
  obtain ⟨G,hG⟩ := he U hu ht hs hr
  have hg : Region s B U a b c G := ⟨h,ho,hc,hn,ha,hu,hs,hr,hG⟩
  exact ⟨G,hG,hg.scalar⟩

end Heat.Helmholtz.Cylinder
