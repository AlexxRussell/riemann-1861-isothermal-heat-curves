module

public import Heat.Helmholtz.ShapeRankOne

@[expose] public section

/-! The cylindrical focal derivative has a fixed complex unit axis. -/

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

variable {q : Q p} {J : Module.End (Q p) (V p)}

lemma Projector.axis (h : Projector C) (ht : divg C = 1) :
    ∃ D : Vec3 ℂ, D ⬝ᵥ D = 1 ∧ move (fixedV p D) C = fixedV p D := by
  obtain ⟨P,hf,he,hp⟩ := h.column ht
  have hn : value P ⬝ᵥ value P ≠ 0 := by rw [←value_dot];exact (hp.map (ev p)).ne_zero
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq (value P ⬝ᵥ value P)⁻¹ zero_lt_two
  refine ⟨α • value P,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,hα,
      inv_mul_cancel₀ hn]
  have hv : fixedV p (α • value P) = number p α • P := by
    have hz : fixedV p (α • value P) = number p α • fixedV p (value P) :=
      funext fun _ => map_mul _ _ _
    rw [hz,← constant_vector hf]
  rw [hv,move_smul_left,he]

lemma Regular.cylinder_axis (h : Regular u) (hd : u * delta u = 1) :
    ∃ D : Vec3 ℂ, D ⬝ᵥ D = 1 ∧ fixedV p D ⬝ᵥ G u = 0 ∧
    ∀ A, move A (center u) = (A ⬝ᵥ fixedV p D) • fixedV p D := by
  have hp : Projector (center u) := ⟨h.center_symm,h.projector hd⟩
  have ht : divg (center u) = 1 := by rw [h.div_center,hd];ring
  obtain ⟨D,hD,hv⟩ := hp.axis ht
  have hn : fixedV p D ⬝ᵥ G u = 0 := by
    rw [← hv]
    exact h.center_tangent.normal _
  have hf : PlaneFrame (G u) (fixedV p D) (G u ⨯₃ fixedV p D) 1 :=
    ⟨h.potential.1,(dotProduct_comm _ _).trans hn,rfl,by rw [fixed_dot,hD,map_one,one_mul]⟩
  refine ⟨D,hD,hn,fun A => ?_⟩
  exact (hf.projector h.center_tangent ((trace_jacobi _).trans ht) hv A).trans
    (by rw [one_mul])

end Heat.Helmholtz.Elliptic
