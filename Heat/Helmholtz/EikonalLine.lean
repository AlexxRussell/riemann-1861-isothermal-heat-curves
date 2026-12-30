module

public import Heat.Helmholtz.EikonalMode
public import Heat.Helmholtz.SingularConverse

@[expose] public section

/-! Every regular pair of basic functions has a varying Gram line with a definite direction. -/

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

open Singular (walk_scalar column column_fixed gramVec alongGram secondGram seed Separate)
open Umbilic (transport_add transport_smul)

variable {c r s t e : germs p}

lemma Regular.components (h : Regular u) (ha : walk (transverse u) a = 0) :
    ∃ r s, Components u.re u.im a r s := by
  obtain ⟨F,hF,rfl⟩ := Singular.rows_of_basic h.independent ha
  exact ⟨_,_,Elliptic.components hF⟩

lemma column_constant (ha : Components u.re u.im a r s) (hb : Components u.re u.im b t e) :
    Umbilic.transport (direction a b) (column r t + column s e) = 0 := by
  have hw (x : germs p) (hx : walk (transverse u) x = 0) :
      walk (direction a b) x = 0 := by
    rw [ha.pair hb,walk_scalar,show walk (direction u.re u.im) x = 0 from hx,mul_zero]
  rw [transport_add,column_fixed (hw _ ha.left) (hw _ hb.left),
    column_fixed (hw _ ha.right) (hw _ hb.right),zero_add]

lemma Potential.gram_first (h : Potential u) (ha : Components u.re u.im a r s)
    (hb : Components u.re u.im b t e) :
    alongGram a b = walk (direction a b) (Umbilic.speed u.im) • (column r t + column s e) := by
  have hw (x : germs p) (hx : walk (direction u.re u.im) x = 0) :
      walk (direction a b) x = 0 := by rw [ha.pair hb,walk_scalar,hx,mul_zero]
  rw [alongGram,ha.gram hb h.orthogonal,transport_add,transport_smul,transport_smul,
    column_fixed (hw _ ha.left) (hw _ hb.left),column_fixed (hw _ ha.right) (hw _ hb.right),
    h.speed,Umbilic.walk_add,Singular.walk_one,zero_add,smul_zero,smul_zero,add_zero,add_zero,
    smul_add]

lemma Potential.gram_second (h : Potential u) (ha : Components u.re u.im a r s)
    (hb : Components u.re u.im b t e) :
    secondGram a b = walk (direction a b) (walk (direction a b) (Umbilic.speed u.im)) •
      (column r t + column s e) := by
  rw [secondGram,h.gram_first ha hb,transport_smul,column_constant ha hb,smul_zero,add_zero]

def gramDet (v : Point) := v 0 * v 2 - v 1 ^ 2

lemma gramDet_column (r s t e a : germs p) :
    gramDet (seed (a • (column r t + column s e))) =
      (evaluate p a * evaluate p (r*e-s*t))^2 := by
  simp only [gramDet,seed,column,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Matrix.cons_val,
    map_mul,map_add,map_sub]
  ring

lemma Regular.line (h : Regular u) (ha : walk (transverse u) a = 0)
    (hb : walk (transverse u) b = 0) (hs : Separate a b) :
    0 < gramDet (seed (alongGram a b)) ∧ alongGram a b ⨯₃ secondGram a b = 0 := by
  obtain ⟨r,s,h₁⟩ := h.components ha
  obtain ⟨t,e,h₂⟩ := h.components hb
  have hd := Singular.determinant_unit h₁ h₂ hs
  rw [h.potential.gram_first h₁ h₂,h.potential.gram_second h₁ h₂,gramDet_column]
  refine ⟨sq_pos_of_ne_zero ?_,?_⟩
  · rw [h₁.pair h₂,walk_scalar]
    exact mul_ne_zero (((hd.mul h.varying).map (evaluate p)).ne_zero)
      ((hd.map (evaluate p)).ne_zero)
  simp only [map_smul,LinearMap.smul_apply,cross_self,smul_zero]

lemma Regular.rank (h : Regular u) (ha : walk (transverse u) a = 0)
    (hb : walk (transverse u) b = 0) (hc : walk (transverse u) c = 0) :
    Line.grad c ⬝ᵥ direction a b = 0 := by
  obtain ⟨r,s,h₁⟩ := h.components ha
  obtain ⟨t,e,h₂⟩ := h.components hb
  rw [h₁.pair h₂,dotProduct_smul,dotProduct_comm,show direction u.re u.im ⬝ᵥ Line.grad c = 0
    from hc,smul_zero]

end Heat.Helmholtz.Elliptic
