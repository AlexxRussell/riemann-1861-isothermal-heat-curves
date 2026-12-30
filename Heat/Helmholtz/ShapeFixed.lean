module

public import Heat.Helmholtz.ShapeChain

@[expose] public section

/-! In the harmonic branch the projective null direction of the Hessian is constant. -/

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

lemma ray_nonzero (he : IsUnit (L ⬝ᵥ B)) : value L ≠ 0 := by
  intro hz
  have hh := (he.map (ev p)).ne_zero
  rw [value_dot,hz,zero_dotProduct] at hh
  exact hh rfl

lemma UnitRay.flat_move (h : UnitRay N B L) (hd : divg N = 0) (A : V p) :
    ∃ t : Q p, move A N = t • L := by
  obtain ⟨k,t,hs⟩ := h.shape
  have he := h.trace hs
  rw [hd] at he
  have hz : k = 0 := (two p).mul_left_cancel (by rw [mul_zero,he])
  exact ⟨t*(A ⬝ᵥ L),by rw [hs,hz,zero_smul,zero_add]⟩

lemma UnitRay.flat_parallel (h : UnitRay N B L) (hd : divg N = 0) (A : V p) :
    ∃ t : Q p, move A L = t • L := by
  apply null_multiple h.null h.transverse h.tangent h.one
  · have hh := along_norm A L
    rw [h.null,along_zero,dotProduct_comm (move A L)] at hh
    exact (two p).mul_left_cancel (by rw [mul_zero,hh])
  obtain ⟨t,ht⟩ := h.flat_move hd A
  have he := along_dot A L N
  rw [h.tangent,along_zero,ht,dotProduct_smul,h.null,smul_zero,add_zero] at he
  exact he.symm

lemma fixed_line (hn : value L ≠ 0) (h : ∀ A, ∃ t : Q p, move A L = t • L) :
    ∃ k : Q p, IsUnit k ∧ ∃ D : Vec3 ℂ, k • L = fixedV p D := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hu : IsUnit (L i) := unit hi
  obtain ⟨k,hk⟩ := hu.exists_left_inv
  have hc (A : V p) : move A (k • L) = 0 := by
    obtain ⟨t,ht⟩ := h A
    have he := congrArg (along A) hk
    rw [along_mul,along_one,show along A (L i) = t * L i from congrFun ht i] at he
    have hz : along A k + k*t = 0 := hu.mul_right_cancel (by rw [add_mul,mul_assoc,he,zero_mul])
    rw [move_smul,ht,smul_smul,←add_smul,hz,zero_smul]
  exact ⟨k,isUnit_of_mul_isUnit_left (show IsUnit (k*L i) from hk.symm ▸ isUnit_one),
    _,constant_vector hc⟩

lemma Regular.flat_fixed (h : Regular u) (hd : delta u = 0) :
    ∃ D : Vec3 ℂ, D ≠ 0 ∧ D ⬝ᵥ D = 0 ∧ fixedV p D ⬝ᵥ G u = 0 := by
  have hr := h.flat_ray hd
  have hh := ray_nonzero hr.transverse
  obtain ⟨k,hk,D,he⟩ := fixed_line hh (hr.flat_parallel hd)
  refine ⟨D,?_,?_,?_⟩
  · rw [← value_fixed p D,← he,value_smul]
    exact smul_ne_zero (hk.map (ev p)).ne_zero hh
  · rw [← value_fixed p D,← value_dot,← he,smul_dotProduct,dotProduct_smul,
      hr.null,smul_zero,smul_zero,map_zero]
  rw [← he,smul_dotProduct,hr.tangent,smul_zero]

end Heat.Helmholtz.Elliptic
