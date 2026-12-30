module

public import Heat.Helmholtz.NullScale

@[expose] public section

/-! The mixed-derivative identities flatten a projectively constant invertible Hessian. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r P Q s t : Frac o} {μ ν ρ : ℝ}

lemma scales_closed (h : ∀ u : Point, dir u m = p*dir u a+q*dir u b)
    (hp : X p = s*p) (hq : X q = s*q) (hp' : Y p = t*p) (hq' : Y q = t*q) :
    t*X m = s*Y m := by
  have he : X m = p*X a+q*X b := h _
  have hf : Y m = p*Y a+q*Y b := h _
  have hg := YX m
  rw [he,hf] at hg
  simp only [X_add,Y_add,X_mul,Y_mul,hp,hq,hp',hq',YX] at hg
  rw [he,hf]
  linear_combination hg

lemma Profile.jac (h : Profile a b c m n p q r) : Jac m n = (p*r-q^2)*Jac a b := by
  unfold Jac X Y
  simp only [h.dm,h.dn]
  ring

lemma Profile.horizontal (h : Profile a b c m n p q r) (hj : Jac a b ≠ 0)
    (hx : Scales p q r (axis 0)) (hy : Scales p q r (axis 1)) :
    Vertical p ∧ Vertical q ∧ Vertical r := by
  obtain ⟨s,hp,hq,hr⟩ := hx
  obtain ⟨t,hp',hq',hr'⟩ := hy
  have hm := scales_closed h.dm hp hq hp' hq'
  have hn := scales_closed h.dn hq hr hq' hr'
  have hw : Jac m n ≠ 0 := by rw [h.jac]; exact mul_ne_zero h.inv hj
  unfold Jac at hw
  have hs : s = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hw
    linear_combination X n*hm-X m*hn
  have ht : t = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hw
    linear_combination Y n*hm-Y m*hn
  simp only [hs,ht,zero_mul] at hp hq hr hp' hq' hr'
  exact ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,⟨hr,hr'⟩⟩

lemma Vertical.constant_of_transport (h : Vertical p) (hj : Jac a b ≠ 0) (ht : T a b p = 0) :
    ∃ t : ℝ, p = C o t := by
  rw [h.transport] at ht
  exact constant h.1 h.2 ((mul_eq_zero.mp ht).resolve_left hj)

theorem Ratio.constant_hessian (h : Ratio a b P Q) (hp : Profile a b c m n p q r)
    (ht : Trace a b p q r) (he : Oscillator a b c μ ν ρ)
    (hv : Vertical P) (hw : Vertical Q) (hq : Q ≠ 0) :
    ∃ x y z : ℝ, p = C o x ∧ q = C o y ∧ r = C o z := by
  obtain ⟨hx,hy⟩ := h.projective hp ht he hv hw hq
  have hj := h.jac_ne hq
  obtain ⟨hp',hq',hr'⟩ := hp.horizontal hj hx hy
  obtain ⟨x,hx⟩ := hp'.constant_of_transport hj hp.dp
  obtain ⟨y,hy⟩ := hq'.constant_of_transport hj hp.dq
  obtain ⟨z,hz⟩ := hr'.constant_of_transport hj hp.dr
  exact ⟨x,y,z,hx,hy,hz⟩

end Heat.Helmholtz.Null
