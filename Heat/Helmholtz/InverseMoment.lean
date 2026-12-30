module

public import Heat.Helmholtz.InverseEquation

@[expose] public section

/-! Complexified harmonic moments, including the real structure needed for conjugate selected-root equations. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (c_parts lift_small c_lower c_zero c_divide c_product c_eval implicit critical)
variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {t : Sheet H}
  {f g m l a b : germs p} {n k d : ℕ} {A B : Bin p} {u v w : GA p} {z : ℂ}


open Complex

variable {P : RingC}

def realForm (d : ℕ) (P : RingC) : germs p →+ ℂ :=
  AddMonoidHom.mk' (fun f => form d f P) (fun f g => form_add d f g P)

def cForm (d : ℕ) (P : RingC) : GA p →+ ℂ :=
  AddMonoidHom.mk' (fun w => realForm d P w.re + I * realForm d P w.im)
    (by intro u v; simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]; ring)

lemma cForm_apply (d : ℕ) (P : RingC) (w : GA p) :
    cForm d P w = realForm d P w.re + I * realForm d P w.im := rfl

lemma cForm_lift (d : ℕ) (P : RingC) (f : germs p) :
    cForm d P (lift p f) = form d f P := by
  rw [cForm_apply,ScalarJet.lift_im,map_zero,mul_zero,add_zero]
  rfl

lemma cForm_zero (h : w ∈ cvanish p n) (P : RingC) : cForm n P w = 0 := by
  change form n w.re P + I * form n w.im P = _
  rw [form_zero (c_parts.mp h).1,form_zero (c_parts.mp h).2,mul_zero,zero_add]

lemma cForm_eq (h : tr p n u = tr p n v) (P : RingC) : cForm n P u = cForm n P v := by
  rw [←sub_eq_zero,←map_sub]
  exact cForm_zero (tr_eq.mp h) _

lemma read_parts (u : GA p) : read p u = ev u.re + I * ev u.im := by
  apply Complex.ext <;> simp [ev]

lemma cForm_mul (u : GA p) (h : ∀ k < d, v ∈ cvanish p k) (P : RingC) :
    cForm d P (u*v) = read p u * cForm d P v := by
  have ha (a : germs p) : realForm d P (a*v.re) = ev a * realForm d P v.re :=
    form_mul _ _ (fun j hj => (c_parts.mp (h j hj)).1) _
  have hb (a : germs p) : realForm d P (a*v.im) = ev a * realForm d P v.im :=
    form_mul _ _ (fun j hj => (c_parts.mp (h j hj)).2) _
  simp only [cForm_apply,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,
    add_zero,one_mul,neg_mul,map_add,map_neg,ha,hb,read_parts]
  linear_combination -ev u.im * realForm d P v.im * I_sq

def polarity (p : Point) (b : Bool) : GA p →+* GA p :=
  if b then starRingEnd _ else RingHom.id _

def sign (b : Bool) (q : Direction) : Direction := if b then star q else q

lemma polarity_small (b : Bool) (h : u ∈ cvanish p n) :
    polarity p b u ∈ cvanish p n := by
  cases b
  · exact h
  exact ScalarJet.c_star h

lemma polarity_lift (b : Bool) (a : germs p) : polarity p b (lift p a) = lift p a := by
  cases b
  · rfl
  change star (lift p a) = _
  apply QuadraticAlgebra.ext <;> simp

lemma read_ray (b : Bool) (w : GA p) (i : Fin 3) :
    read p (polarity p b ((qcoord p i).eval w)) =
      sign b (direction (some (read p w))) i := by
  have h : read p ((qcoord p i).eval w) = direction (some (read p w)) i := by
    rw [←eval_map_apply,q_read,direction,Function.comp_apply,finite_spot]
  cases b
  · exact h
  change read p (star ((qcoord p i).eval w)) = star (direction (some (read p w)) i)
  rw [ScalarJet.read_star,h]

end Heat.Helmholtz.Invertible
