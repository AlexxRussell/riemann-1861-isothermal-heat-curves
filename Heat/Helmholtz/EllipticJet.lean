module

public import Heat.Helmholtz.EllipticForce

@[expose] public section

/-! Complex coordinates on a real jet quotient and comparison through a simple root. -/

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

open Singular (Step Lead pairA pairB)
open Recovery (strand prior level same same_mem lower_grad modI)
open Umbilic (Vec)
variable {I : Ideal (germs p)} {n d : ℕ} {Z : Vec p} {v₀ : ℂ}

abbrev cut (I : Ideal (germs p)) (n : ℕ) :=
  QuadraticAlgebra.mapRingHom (modI (Recovery.jet I n)) (-1) 0

lemma cut_iff : cut I d f = cut I d g ↔
    modI (Recovery.jet I d) f.re = modI (Recovery.jet I d) g.re ∧
    modI (Recovery.jet I d) f.im = modI (Recovery.jet I d) g.im := by
  constructor
  · exact fun h => ⟨congrArg QuadraticAlgebra.re h,congrArg QuadraticAlgebra.im h⟩
  exact fun ⟨hr,hi⟩ => QuadraticAlgebra.ext hr hi

lemma cut_real (h : modI (Recovery.jet I d) a = modI (Recovery.jet I d) b) :
    cut I d (emb p a) = cut I d (emb p b) := cut_iff.mpr ⟨h,rfl⟩

lemma cut_down (h : cut I (d+1) f = cut I (d+1) g) : cut I d f = cut I d g := by
  obtain ⟨hr,hi⟩ := cut_iff.mp h
  exact cut_iff.mpr ⟨same (Recovery.down (same_mem hr)),same (Recovery.down (same_mem hi))⟩

lemma cut_grad (h : cut I (d+1) f = cut I (d+1) g) (i : Fin 3) :
    cut I d (G f i) = cut I d (G g i) := by
  have ht {a b : germs p} (ha : modI (Recovery.jet I (d+1)) a = modI (Recovery.jet I (d+1)) b) :
      modI (Recovery.jet I d) (Line.grad a i) = modI (Recovery.jet I d) (Line.grad b i) := by
    have hh := lower_grad (same_mem ha) i
    rw [Line.grad_sub,Pi.sub_apply] at hh
    exact same hh
  obtain ⟨hr,hi⟩ := cut_iff.mp h
  exact cut_iff.mpr ⟨ht hr,ht hi⟩

lemma cut_root (hx : Branch X z) (hy : Branch Y w) (he : ev p w = ev p z)
    (hu : cut I d (row Y.U 0 0) = cut I d (row X.U 0 0))
    (hv : cut I d (row Y.V 0 0) = cut I d (row X.V 0 0)) :
    cut I d w = cut I d z := by
  have hh : IsUnit (w+z+2*row X.V 0 0) := by
    apply unit
    have ht := (hx.simple.map (ev p)).ne_zero
    rw [gap,map_mul,map_add,map_ofNat] at ht
    rw [map_add,map_add,map_mul,map_ofNat,he,show ∀ a b : ℂ, a+a+2*b=2*(a+b)
      from fun _ _ => by ring]
    exact ht
  have h₁ := congrArg (cut I d) hx.root
  have h₂ := congrArg (cut I d) hy.root
  apply (hh.map (cut I d)).mul_left_cancel
  simp only [map_add,map_mul,map_ofNat,map_pow,map_zero,hu,hv] at h₁ h₂ ⊢
  linear_combination h₂-h₁

lemma cut_sqrt (hu : IsUnit z) (he : ev p w = ev p z)
    (hh : cut I d (w^2) = cut I d (z^2)) : cut I d w = cut I d z := by
  have hv : IsUnit (w+z) := by
    apply unit
    rw [map_add,he,← two_mul]
    exact mul_ne_zero two_ne_zero (hu.map (ev p)).ne_zero
  apply (hv.map (cut I d)).mul_left_cancel
  rw [map_add]
  rw [map_pow,map_pow] at hh
  linear_combination hh

end Heat.Helmholtz.Elliptic
