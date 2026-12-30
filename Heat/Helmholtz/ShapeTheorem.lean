module

public import Heat.Helmholtz.ShapeSphere

@[expose] public section

/-! Three explicit normal forms for regular complex unit potentials in three dimensions. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

variable {P R : V p} {α β γ : Q p}

def Geometry (u : Q p) :=
  HarmonicNormal u ∨ (IsUnit u ∧ Cylinder u) ∨ (IsUnit u ∧ SphericalNormal u)

lemma Geometry.potential (h : Geometry u) : Potential u := by
  rcases h with hf|⟨hu,hc⟩|⟨hu,hs⟩
  · exact ⟨hf.equations.1,Or.inl hf.equations.2⟩
  · obtain ⟨hn,he⟩ := hc.equations hu
    exact ⟨hn,Or.inr ⟨hu,1,Or.inl rfl,by rw [he,map_one,map_one]⟩⟩
  obtain ⟨hn,he⟩ := hs.equations hu
  exact ⟨hn,Or.inr ⟨hu,2,Or.inr rfl,by rw [he,map_ofNat,map_ofNat]⟩⟩

lemma Regular.geometry (h : Regular u) : Geometry u := by
  rcases h.potential.2 with hd|⟨hu,n,hn,he⟩
  · exact Or.inl (h.harmonic hd)
  right
  rcases hn with rfl|rfl
  · rw [map_one,map_one] at he
    exact Or.inl ⟨hu,h.cylinder he⟩
  rw [map_ofNat,map_ofNat] at he
  exact Or.inr ⟨hu,h.spherical hu he⟩

theorem geometry_iff :
    Regular u ↔ IsUnit (transverse u ⬝ᵥ transverse u) ∧
      IsUnit (walk (transverse u) (Umbilic.speed u.im)) ∧ Geometry u :=
  ⟨fun h => ⟨h.independent,h.varying,h.geometry⟩,fun ⟨hi,hv,he⟩ => ⟨he.potential,hi,hv⟩⟩

theorem repeated_iff (h : Regular u) :
    Repeated u ↔ HarmonicNormal u ∨ IsUnit u ∧ SphericalNormal u := by
  constructor
  · rintro (hd|hd)
    · exact Or.inl (h.harmonic hd)
    have hu := isUnit_of_mul_isUnit_left (show IsUnit (u*delta u) from hd.symm ▸ two p)
    exact Or.inr ⟨hu,h.spherical hu hd⟩
  rintro (hf|⟨hu,hs⟩)
  · exact Or.inl hf.equations.2
  exact Or.inr (hs.equations hu).2

end Heat.Helmholtz.Elliptic
