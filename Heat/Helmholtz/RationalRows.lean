module

public import Heat.Helmholtz.RationalState

@[expose] public section

/-! All polynomial rows whose dot product with the unknown tuple has a known rational expression. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {R : Type*} [CommRing R] {Ω I : Type*}
  {τ : Ω → R →+* ℝ} {s : I → R} {f g h : R}

variable {J : Type*} [Fintype J] {u : J → R} {x : Ω} {v : J → ℝ} {r t : ℝ}

def form (e : Poly I →+* R) (u : J → R) (a : J → Poly I) := ∑ i, e (a i) * u i

lemma form_zero (e : Poly I →+* R) (u : J → R) : form e u 0 = 0 := by simp [form]

lemma form_add (e : Poly I →+* R) (u : J → R) (a b : J → Poly I) :
    form e u (a+b) = form e u a + form e u b := by
  simp only [form,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]

lemma form_smul (e : Poly I →+* R) (u : J → R) (m : Poly I) (a : J → Poly I) :
    form e u (m • a) = e m * form e u a := by
  simp only [form,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum]

lemma form_single [DecidableEq J] (e : Poly I →+* R) (u : J → R) (j : J) :
    form e u (Pi.single j 1) = u j := by
  unfold form
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Pi.single_eq_same,map_one,one_mul]
  intro i _ hi
  rw [Pi.single_eq_of_ne hi,map_zero,zero_mul]

def rows (τ : Ω → R →+* ℝ) (s : I → R) (u : J → R) : Submodule (Poly I) (J → Poly I) where
  carrier := {a | Known τ s (form (applyAt s) u a)}
  zero_mem' := show Known τ s (form (applyAt s) u 0) from by rw [form_zero];exact Known.zero
  add_mem' := by
    intro a b ha hb
    change Known τ s (form (applyAt s) u (a+b))
    rw [form_add]
    exact Known.add ha hb
  smul_mem' := by
    intro m a ha
    change Known τ s (form (applyAt s) u (m • a))
    rw [form_smul]
    exact (Known.poly _).mul ha

def mark (τ : Ω → R →+* ℝ) (s : I → R) (x : Ω) := (τ x).comp (applyAt s)

def Probe (τ : Ω → R →+* ℝ) (s : I → R) (u : J → R) (x : Ω) (v : J → ℝ) :=
  ∀ a ∈ rows τ s u, form (mark τ s x) v a = 0

def Lead (τ : Ω → R →+* ℝ) (s : I → R) (u : J → R) (x : Ω) (v : J → ℝ) (f : R) (r : ℝ) :=
  ∃ (d : Poly I) (a : J → Poly I), Good τ (applyAt s d) ∧
    Known τ s (applyAt s d * f - form (applyAt s) u a) ∧
    mark τ s x d * r = form (mark τ s x) v a

lemma Probe.kill (hv : Probe τ s u x v) (hf : Known τ s f)
    (hr : Lead τ s u x v f r) : r = 0 := by
  obtain ⟨d,a,hd,ha,he⟩ := hr
  have h : a ∈ rows τ s u := by
    change Known τ s (form (applyAt s) u a)
    simpa only [sub_sub_cancel] using ((Known.poly d).mul hf).sub ha
  rw [hv a h] at he
  exact (mul_eq_zero.mp he).resolve_left (hd x)

end Heat.Helmholtz.Rational
