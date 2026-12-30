module

public import Heat.Flows.TranslationPlaneAlternatives

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Plane
variable {P : Plane K}

def Constant (P : Plane K) (v : K) := P.X v = 0 ∧ P.Y v = 0 ∧ P.Z v = 0

theorem Height.classification [CharZero K] (h : P.Height r)
    (hx : P.X P.scale = P.scale*P.X g) (hy : P.Y P.scale = P.scale*P.Y g) (hz : P.Z g = 0)
    (hb : P.F r P.scale (P.G r P.scale) = 0) (hd : P.F r P.scale (P.lap r) = 0)
    (hv : P.F r P.scale (P.G P.scale P.scale) ≠ 0)
    (hf : P.F r P.scale f = 0) (hg : P.F r P.scale (P.lap f) = 0)
    (hk : P.F r P.scale (P.lap (P.lap f)) = 0)
    (hl : P.F r P.scale (P.lap (P.lap (P.lap f))) = 0)
    (hi : P.F f (P.lap f) b ≠ 0) :
    ∃ c, c ≠ 0 ∧ P.Constant c ∧
      ((∃ d, P.Constant d ∧ P.lap r = 0 ∧ P.lap g = 0 ∧ P.G r g = P.scale^2*(c*g+d)) ∨
        (P.lap r = -c*P.scale^2 ∧ P.lap g = c^2*P.scale^2 ∧ P.G r g = -c*P.scale^2)) := by
  have H := h.geometry hb hd hv
  obtain ⟨hc,he⟩ := h.cyclic H hf hg hk hl hi
  obtain ⟨ha,ht,hw⟩ := h.log H hx hy hz
  rw [show P.frame.lap = P.lap from funext h.laplacian] at hw
  refine ⟨_,hc,h.constant_frame H H.rc H.tc H.dc,?_⟩
  rw [h.normalized,hw,h.product hx hy hz]
  rcases he with ⟨hu,hv⟩|⟨hu,hv,hw⟩
  · have hz' : P.frame.R g = 0 := hz
    refine Or.inl ⟨P.frame.u-P.frame.c*g,h.constant_frame H ?_ ?_ ?_,?_,?_,?_⟩
    · rw [map_sub,Derivation.leibniz,hz',H.rc,H.ru]; simp
    · rw [map_sub,Derivation.leibniz,ht,H.tc,H.tu]; simp
    · rw [map_sub,Derivation.leibniz,ha,H.dc,H.du,hu]; simp
    · rw [hu,mul_zero]
    · rw [hv,mul_zero]
    ring
  exact Or.inr (by rw [hu,hv,hw]; exact ⟨mul_comm ..,mul_comm ..,mul_comm ..⟩)

end Plane

end TranslationODE
end Heat.Flows
