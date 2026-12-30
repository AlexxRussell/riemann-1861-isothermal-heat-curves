module

public import Heat.Helmholtz.EikonalComponents

@[expose] public section

/-! The complex eikonal equation gives orthogonal real labels with squared speeds differing by one. -/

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

def transverse (s : Q p) := direction s.re s.im

structure Regular (s : Q p) : Prop where
  potential : Potential s
  independent : IsUnit (transverse s ⬝ᵥ transverse s)
  varying : IsUnit (walk (transverse s) (Umbilic.speed s.im))

lemma Potential.speed (h : Potential u) : Umbilic.speed u.re = 1+Umbilic.speed u.im := by
  have hh := congrArg QuadraticAlgebra.re h.1
  simp only [dotProduct,Fin.sum_univ_three,QuadraticAlgebra.re_add,QuadraticAlgebra.re_one,
    G_re,G_im,real_mul] at hh
  simp only [Umbilic.speed,dotProduct,Fin.sum_univ_three]
  linear_combination hh

lemma Potential.orthogonal (h : Potential u) : walk (Line.grad u.re) u.im = 0 := by
  have hh := congrArg QuadraticAlgebra.im h.1
  simp only [dotProduct,Fin.sum_univ_three,QuadraticAlgebra.im_add,QuadraticAlgebra.im_one,
    G_re,G_im,imag_mul] at hh
  apply mul_left_cancel₀ (Umbilic.two_ne p)
  simp only [walk,dotProduct,Fin.sum_univ_three]
  linear_combination hh

lemma along_components (U : Umbilic.Vec p) (g : Q p) :
    (along (realV U) g).re = walk U g.re ∧ (along (realV U) g).im = walk U g.im := by
  simp only [along,realV,dotProduct,Fin.sum_univ_three,QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add,walk,real_mul,imag_mul,G_re,G_im,emb_re,emb_im,zero_mul,
    sub_zero,add_zero,and_self]

lemma delta_components (s : Q p) : (delta s).re = Line.lap s.re ∧ (delta s).im = Line.lap s.im := by
  simp only [delta,divg,Fin.sum_univ_three,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    G_re,G_im,Recovery.trace_sum,and_self]

lemma tangent_kills (s : Q p) : along (realV (transverse s)) s = 0 := by
  obtain ⟨hr,hi⟩ := along_components (transverse s) s
  exact eq (hr.trans (Singular.direction_left _ _)) (hi.trans (Singular.direction_right _ _))

lemma Potential.stationary (h : Potential u) :
    walk (transverse u) (Line.lap u.re) = 0 ∧ walk (transverse u) (Line.lap u.im) = 0 := by
  have hh : along (realV (transverse u)) (delta u) = 0 := by
    rcases h.2 with hd|⟨hu,n,hn,he⟩
    · rw [hd,along_zero]
    have hh := congrArg (along (realV (transverse u))) he
    have hz : along (realV (transverse u)) (emb p (Null.const p n)) = 0 := by
      rcases hn with rfl|rfl
      · rw [map_one,map_one,along_one]
      rw [map_ofNat,map_ofNat,along_two]
    rw [along_mul,tangent_kills,zero_mul,zero_add,hz] at hh
    exact hu.mul_left_cancel (by rw [hh,mul_zero])
  obtain ⟨hr,hi⟩ := along_components (transverse u) (delta u)
  rw [hh,(delta_components _).1] at hr
  rw [hh,(delta_components _).2] at hi
  exact ⟨hr.symm,hi.symm⟩

end Heat.Helmholtz.Elliptic
