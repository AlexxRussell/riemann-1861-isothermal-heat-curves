module

public import Heat.Flows.TranslationPlaneLog

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz
open Heat.Helmholtz.Null (Frac germ)
open Moving.Spatial (space)
variable {o : Point} {x y z u v : Frac o}

lemma classification (h : Log y z) (hx : Null.Z x = 1) (hs : Null.G x x = 1+y^2)
    (hb : Null.T x z (Null.G x z) = 0) (hd : Null.T x z (Null.lap x) = 0)
    (hv : Null.T x z (Null.G z z) ≠ 0)
    (hf : Null.T x z u = 0) (hg : Null.T x z (Null.lap u) = 0)
    (hk : Null.T x z (Null.lap (Null.lap u)) = 0)
    (hl : Null.T x z (Null.lap (Null.lap (Null.lap u))) = 0)
    (hi : Null.T u (Null.lap u) v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      ((∃ d : ℝ, Null.lap x = 0 ∧ Null.lap z = 0 ∧
        Null.G x z = y^2*(Null.C o c*z + Null.C o d)) ∨
        (Null.lap x = -(Null.C o c)*y^2 ∧ Null.lap z = (Null.C o c)^2*y^2 ∧
          Null.G x z = -(Null.C o c)*y^2)) := by
  have hh := height hx h.zcoord h.nonzero hs
  have tr (f : Frac o) (he : Null.T x z f = 0) : (coord x y).F x y f = 0 := by
    change Null.T x y f = 0
    rw [h.tangent,he,mul_zero]
  obtain ⟨c,hc,⟨cx,cy,cz⟩,he⟩ := hh.classification (g := z) (f := u) (b := v)
    h.x h.ycoord h.fixed (h.basic hb) (tr _ hd) (h.varies hv)
    (tr _ hf) (tr _ hg) (tr _ hk) (tr _ hl) hi
  obtain ⟨C,rfl⟩ := Null.constant (f := c) cx cy cz
  refine ⟨C,fun e => hc (by rw [e,map_zero]),?_⟩
  rcases he with ⟨d,⟨dx,dy,dz⟩,hw⟩|hw
  · obtain ⟨D,rfl⟩ := Null.constant (f := d) dx dy dz
    exact Or.inl ⟨D,hw⟩
  exact Or.inr hw

end Spatial

end TranslationODE
end Heat.Flows
