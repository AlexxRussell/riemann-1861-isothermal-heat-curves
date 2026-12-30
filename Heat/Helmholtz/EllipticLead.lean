module

public import Heat.Helmholtz.EllipticTangent

@[expose] public section

/-! Complex linearization using arbitrary test multipliers on the discrepancy of two analytic germs. -/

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

def degree (Z : Vec p) (n : ℕ) : Q p →+ ℂ where
  toFun t := ⟨level Z n t.re,level Z n t.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' a b := by apply Complex.ext <;> simp

def Top (Z : Vec p) (n : ℕ) (i : Fin 3) (f g : Q p) (r : ℂ) :=
  ∀ t, degree Z n (G (t*(g-f)) i) = ev p t * r

lemma Top.real {r : ℝ} (h : Lead Z n i a b r) :
    Top Z n i (emb p a) (emb p b) (↑r) := by
  intro t
  rw [← map_sub]
  apply Complex.ext
  · change level Z n (Line.grad ((t*emb p (b-a)).re) i) = _
    simp only [real_mul,emb_im,emb_re,mul_zero,sub_zero,h _,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,ev_re]
  change level Z n (Line.grad ((t*emb p (b-a)).im) i) = _
  simp only [imag_mul,emb_im,emb_re,mul_zero,zero_add,h _,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,ev_im]

lemma Top.add {r s : ℂ} (ha : Top Z n i f g r) (hb : Top Z n i u v s) :
    Top Z n i (f+u) (g+v) (r+s) := by
  intro t
  rw [show g+v-(f+u) = (g-f)+(v-u) by ring,mul_add,G_add,Pi.add_apply,map_add,
    ha t,hb t,mul_add]

lemma Top.sum {ι : Type*} [Fintype ι] {A B : ι → Q p} {s : ι → ℂ}
    (h : ∀ j, Top Z n i (A j) (B j) (s j)) :
    Top Z n i (∑ j, A j) (∑ j, B j) (∑ j, s j) := by
  intro t
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,G_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h j t

lemma Top.mul_const {r : ℂ} (ha : Top Z n i f g r) (u : Q p) :
    Top Z n i (u*f) (u*g) (ev p u*r) := by
  intro t
  rw [← mul_sub,← mul_assoc,ha (t*u),map_mul,mul_assoc]

lemma Top.const (he : cut (strand Z n) 1 g = cut (strand Z n) 1 f) :
    Top Z n i f g 0 := by
  obtain ⟨hr,hi⟩ := cut_iff.mp he
  have hh := (Top.real (Lead.const (i:=i) hr)).add
    ((Top.real (Lead.const (i:=i) hi)).mul_const (imag p))
  rwa [express,express,Complex.ofReal_zero,mul_zero,add_zero] at hh

lemma Top.scale {r : ℂ} (h : Top Z n i f g r)
    (he : cut (strand Z n) 1 v = cut (strand Z n) 1 u) :
    Top Z n i (u*f) (v*g) (ev p u*r) := by
  intro t
  rw [show t*(v*g-u*f) = (t*g)*(v-u)+(t*u)*(g-f) by ring,G_add,Pi.add_apply,map_add,
    Top.const (i:=i) he (t*g),h (t*u),mul_zero,zero_add,map_mul,mul_assoc]

lemma Top.right {r : ℂ} (h : Top Z n i f g r)
    (he : cut (strand Z n) 1 v = cut (strand Z n) 1 u) :
    Top Z n i (f*u) (g*v) (r*ev p u) := by
  rw [mul_comm f,mul_comm g,mul_comm r]
  exact h.scale he

lemma Top.zero {r : ℂ} (h : Top Z n i f g r) (hf : f = 0) (hg : g = 0) : r = 0 := by
  have hh := h 1
  simp only [hf,hg,sub_self,mul_zero,G_zero,Pi.zero_apply,map_zero,map_one,one_mul] at hh
  exact hh.symm

end Heat.Helmholtz.Elliptic
