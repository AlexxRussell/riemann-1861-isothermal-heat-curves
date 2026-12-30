module

public import Heat.Helmholtz.EikonalPrimitive

@[expose] public section

/-! The persistent vanishing-defect branch always has a complex unit potential, with either zero drift or spherical drift. -/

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

def Potential (s : Q p) :=
  G s ⬝ᵥ G s = 1 ∧ (delta s = 0 ∨
    IsUnit s ∧ ∃ n : ℝ, (n = 1 ∨ n = 2) ∧ s * delta s = emb p (Null.const p n))

def Repeated (s : Q p) := delta s = 0 ∨ s * delta s = 2

theorem Gauge.potential (h : Gauge X z f) (hs : System M X) :
    ∃ s : Q p, G s = field X z f ∧ Potential s ∧ Repeated s := by
  by_cases hz : ev p (divg (field X z f)) = 0
  · have hd := riccati_zero (h.riccati hs) hz
    obtain ⟨s,he⟩ := primitive (h.closed hs) hd
    have hh : delta s = 0 := by rw [delta,he,hd]
    refine ⟨s,he,⟨?_,Or.inl hh⟩,Or.inl hh⟩
    rw [he,h.speed hs]
  obtain ⟨s,hu,he,hg⟩ := inverse_potential (h.riccati hs) (Elliptic.unit hz)
  have hh : s * delta s = 2 := by rw [delta,he,hg]
  refine ⟨s,he,⟨?_,Or.inr ⟨hu,2,Or.inr rfl,?_⟩⟩,Or.inr hh⟩
  · rw [he,h.speed hs]
  rw [hh,map_ofNat,map_ofNat]

lemma basic_potential (he : G u = field X z f) : Basic X u := by
  rw [Basic,along,he,field,dotProduct_smul,vert_nv,smul_zero]

end Heat.Helmholtz.Elliptic
