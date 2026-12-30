module

public import Heat.Flows.TranslationPlaneClassification
public import Heat.Flows.MovingGerms
public import Heat.Helmholtz.NullProjection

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

def coord (x y : Frac o) : Plane (Frac o) :=
  ⟨(space o).dir 0,(space o).dir 1,(space o).dir 2,Null.X x/y,Null.Y x/y,y⟩

lemma Z_div (hx : Null.Z x = 0) (hy : Null.Z y = 0) (hn : y ≠ 0) :
    Null.Z (x/y) = 0 := by
  have hh := congrArg Null.Z (div_mul_cancel₀ x hn)
  rw [Null.Z_mul,hx,hy,mul_zero,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right hn

lemma height (hx : Null.Z x = 1) (hy : Null.Z y = 0) (hn : y ≠ 0)
    (hs : Null.G x x = 1+y^2) :
    (coord x y).Height x := by
  have h₁ : Null.X x = y*(Null.X x/y) := (mul_div_cancel₀ _ hn).symm
  have h₂ : Null.Y x = y*(Null.Y x/y) := (mul_div_cancel₀ _ hn).symm
  refine ⟨⟨hn,?_,hy,Z_div ?_ hy hn,Z_div ?_ hy hn,?_,(space o).comm 0 1,
    (space o).comm 2 0,(space o).comm 2 1⟩,h₁,h₂,hx⟩
  · change (Null.X x/y)^2+(Null.Y x/y)^2 = 1
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 hn)]
    rw [Null.G,hx] at hs
    linear_combination hs
  · exact ((space o).comm 2 0 x).trans (by
      change Null.X (Null.Z x) = 0
      rw [hx]; simp [Null.X])
  · exact ((space o).comm 2 1 x).trans (by
      change Null.Y (Null.Z x) = 0
      rw [hx]; simp [Null.Y])
  change Null.X (y*(Null.Y x/y)) = Null.Y (y*(Null.X x/y))
  rw [← h₁,← h₂]
  exact (space o).comm 0 1 x

end Spatial

end TranslationODE
end Heat.Flows
