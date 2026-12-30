module

public import Heat.Helmholtz.RationalRows

@[expose] public section

/-! Linear leading values commute with finite sums and multiplication by known rational functions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {R : Type*} [CommRing R] {Ω I : Type*}
  {τ : Ω → R →+* ℝ} {s : I → R} {f g h : R}

variable {J : Type*} [Fintype J] {u : J → R} {x : Ω} {v : J → ℝ} {r t : ℝ}

lemma Known.lead (hf : Known τ s f) : Lead τ s u x v f 0 := by
  refine ⟨1,0,by rw [map_one];exact good_one _,?_,?_⟩
  · rw [form_zero,map_one,one_mul,sub_zero]
    exact hf
  rw [form_zero,mul_zero]

lemma Lead.variable (j : J) : Lead τ s u x v (u j) (v j) := by
  classical
  refine ⟨1,Pi.single j 1,by rw [map_one];exact good_one _,?_,?_⟩
  · rw [form_single,map_one,one_mul,sub_self]
    exact Known.zero
  rw [form_single,map_one,one_mul]

lemma Lead.add (hf : Lead τ s u x v f r) (hg : Lead τ s u x v g t) :
    Lead τ s u x v (f+g) (r+t) := by
  obtain ⟨a,A,ha,hA,h₁⟩ := hf
  obtain ⟨b,B,hb,hB,h₂⟩ := hg
  refine ⟨a*b,b • A + a • B,by rw [map_mul];exact ha.mul hb,?_,?_⟩
  · rw [form_add,form_smul,form_smul,map_mul]
    convert ((Known.poly b).mul hA).add ((Known.poly a).mul hB) using 1
    ring
  rw [form_add,form_smul,form_smul,map_mul,←h₁,←h₂]
  ring

lemma Lead.left (hf : Lead τ s u x v f r) (hg : Known τ s g) :
    Lead τ s u x v (g*f) (τ x g * r) := by
  obtain ⟨a,A,ha,hA,h₁⟩ := hf
  obtain ⟨b,c,hb,hc⟩ := hg
  refine ⟨a*b,c • A,by rw [map_mul];exact ha.mul hb,?_,?_⟩
  · rw [form_smul,map_mul,←hc]
    convert (Known.poly c).mul hA using 1
    rw [←hc]
    ring
  have he : mark τ s x b * τ x g = mark τ s x c := (map_mul _ _ _).symm.trans (congrArg (τ x) hc)
  rw [form_smul,map_mul,←h₁,←he]
  ring

lemma Lead.right (hf : Lead τ s u x v f r) (hg : Known τ s g) :
    Lead τ s u x v (f*g) (r * τ x g) := by
  rw [mul_comm,mul_comm r]
  exact hf.left hg

lemma Lead.neg (hf : Lead τ s u x v f r) : Lead τ s u x v (-f) (-r) := by
  simpa only [map_neg,map_one,neg_mul,one_mul] using hf.left Known.one.neg

lemma Lead.sub (hf : Lead τ s u x v f r) (hg : Lead τ s u x v g t) :
    Lead τ s u x v (f-g) (r-t) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact hf.add hg.neg

lemma Probe.unique (hv : Probe τ s u x v)
    (hf : Lead τ s u x v f r) (hg : Lead τ s u x v f t) : r = t := by
  have hh := hf.sub hg
  rw [sub_self] at hh
  exact sub_eq_zero.mp (hv.kill Known.zero hh)

lemma Lead.sum {K : Type*} [Fintype K] {F : K → R} {G : K → ℝ}
    (h : ∀ i, Lead τ s u x v (F i) (G i)) :
    Lead τ s u x v (∑ i, F i) (∑ i, G i) := by
  classical
  generalize (Finset.univ : Finset K) = H
  induction H using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Known.zero.lead
  | @insert i H hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi];exact (h i).add ih

end Heat.Helmholtz.Rational
