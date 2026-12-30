module

public import Heat.Helmholtz.CylinderProfile

@[expose] public section

/-! Two profile charts cover the connected domain, with unique shear parameters. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {U B : Set Point} {a b c : Scalar} {x : Point} {μ ν σ k d : ℝ}

structure Atlas (B : Set Point) (a b c : Scalar) (s : Spec) : Prop where
  coefficient : Coefficient B a b c s.k s.d
  covers : ∀ x ∈ B, regular a b x ∨ regular c b x
  primary : s.OnRegions B a b c
  dual : s.flip.OnRegions B c b a

theorem atlas (h : Triple B a b c s.μ s.ν s.σ) (ho : IsOpen B)
    (he : Coefficient B a b c s.k s.d) : Atlas B a b c s :=
  ⟨he,fun _ hx => covers h ho hx he,regions h ho he,
    regions (s := s.flip) (swapTriple (rotateTriple h)) ho (reverse he)⟩

def Parametrized (B : Set Point) (a b c : Scalar) (μ ν σ : ℝ) :=
  ∃! p : ℝ × ℝ, Atlas B a b c ⟨μ,ν,σ,p.1,p.2⟩

theorem parametrized (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : ¬ Constant B c) (hx : x ∈ B) (hr : FixedAt a b c k x) :
    Parametrized B a b c μ ν σ := by
  obtain ⟨d,hd,_⟩ := of_fixed h ho hc hx hr
  refine ⟨(k,d),atlas (s := ⟨μ,ν,σ,k,d⟩) h ho hd,?_⟩
  intro w hw
  exact Prod.ext (uniqueness h ho hc hx hr.1 hn hw.coefficient hd).1
    (uniqueness h ho hc hx hr.1 hn hw.coefficient hd).2

theorem fixed_atlas (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) (hf : Fiber.Singular.FixedNormal B a b)
    (hz : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) :
    Parametrized B a b c μ ν σ ∨ Parametrized B b a c ν μ σ := by
  rcases access h ho hc hr hf hz with ⟨k,x,hx,hk⟩ | ⟨x,hx,hk⟩
  · exact Or.inl (parametrized h ho hc hr.1.2.2 hx hk)
  exact Or.inr (parametrized (swapTriple h) ho hc hr.1.2.2 hx hk)

end Heat.Helmholtz.Cylinder
