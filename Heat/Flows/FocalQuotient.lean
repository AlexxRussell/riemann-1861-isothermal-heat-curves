module

public import Heat.Flows.FocalExpansion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {w m n g e : K}

namespace Expansion
variable {j A B : K} (h : Expansion P c t u j m n A B)
include h

lemma main (hu : Val P t u v) (hv : v ≠ 0) (hj : Val P t (t*j) k)
    (hm : m ≠ 0) : Val P t (t*c) k := by
  have ht := (Val.param (P := P) (t := t)).sq
  have hn : m*v^2+n*(0:K)^2 ≠ 0 := by
    simpa using mul_ne_zero hm (pow_ne_zero 2 hv)
  have h₁ := ((h.ca.mul hu.sq).add (h.cb.mul ht)).raised
  have h₂ := hj.mul ((h.cm.mul hu.sq).sub (h.cn.mul ht))
  have h₃ := (h.cm.mul hu.sq).add (h.cn.mul ht)
  refine ((h₁.add h₂).div h₃ hn).congr ?_ ?_
  · apply (div_eq_iff h.nz).mpr
    linear_combination -t*h.law
  · apply (div_eq_iff hn).mpr
    ring

lemma reduced (hm : m = 0) : n ≠ 0 ∧ t ≠ 0 ∧
    c*t^2 = A*u^2/n + t^2*B/n - t^2*j := by
  have he := h.law
  have hz := h.nz
  rw [hm,zero_mul,zero_add] at hz
  have hn := left_ne_zero_of_mul hz
  refine ⟨hn,fun ht => hz (by rw [ht,zero_pow (by decide),mul_zero]),?_⟩
  rw [hm] at he
  apply mul_right_cancel₀ hn
  rw [sub_mul,add_mul,div_mul_cancel₀ _ hn,div_mul_cancel₀ _ hn]
  linear_combination he

lemma minor (hj : Val P t (t*j) k) (hm : m = 0) (ha : A = 0) : Val P t (t*c) (-k) := by
  obtain ⟨hn,ht,he⟩ := h.reduced hm
  rw [ha,zero_mul,zero_div,zero_add] at he
  refine (((h.cb.div h.cn hn).raised).sub hj).congr ?_ (zero_sub _)
  apply mul_right_cancel₀ ht
  linear_combination -he

lemma double (hu : Val P t u v) (hv : v ≠ 0) (hj : Val P t (t*j) k)
    (hm : m = 0) (ha : A ≠ 0) : ∃ b, Val P t (t^2*c) b ∧ b ≠ 0 := by
  obtain ⟨hn,_,he⟩ := h.reduced hm
  have hd := (h.ca.mul hu.sq).div h.cn hn
  refine ⟨A*v^2/n,?_,div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hv)) hn⟩
  refine ((hd.add (h.cb.div h.cn hn).raised.raised).sub hj.raised).congr ?_ (by ring)
  linear_combination -he

end Expansion

end Focal
end Heat.Flows
