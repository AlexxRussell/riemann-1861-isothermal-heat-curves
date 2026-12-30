module

public import Heat.Normal.Transversal

@[expose] public section

/-!
# One rational parameter for all homogeneous first integrals

The image of the equal-degree fractions on a transverse line is an
intermediate field of ℝ(t). Lüroth's theorem provides a single generator.
The proof uses no algebraic-dependence criterion or extension of scalars.
-/

noncomputable section
namespace Heat.Normal
open MvPolynomial

structure IntegralForm (T : Field3) (n : ℕ) (f : Poly) : Prop where
  degree : f.IsHomogeneous n
  killed : transport T f = 0

namespace IntegralForm
variable {T : Field3} {m n : ℕ} {p q : Poly}

lemma zero (T : Field3) (n : ℕ) : IntegralForm T n 0 :=
  ⟨isHomogeneous_zero Ix ℝ n, by simp [transport]⟩

lemma const (T : Field3) (c : ℝ) : IntegralForm T 0 (C c) :=
  ⟨isHomogeneous_C _ _, by simp [transport]⟩

lemma one (T : Field3) : IntegralForm T 0 1 := by simpa using const T 1

lemma add (hp : IntegralForm T n p) (hq : IntegralForm T n q) :
    IntegralForm T n (p+q) := by
  refine ⟨hp.degree.add hq.degree, ?_⟩
  calc
    _ = transport T p + transport T q := by simp only [transport, map_add]; ring
    _ = 0 := by rw [hp.killed, hq.killed, add_zero]

lemma sub (hp : IntegralForm T n p) (hq : IntegralForm T n q) :
    IntegralForm T n (p-q) := by
  refine ⟨hp.degree.sub hq.degree, ?_⟩
  calc
    _ = transport T p - transport T q := by simp only [transport, map_sub]; ring
    _ = 0 := by rw [hp.killed, hq.killed, sub_self]

lemma mul (hp : IntegralForm T n p) (hq : IntegralForm T m q) :
    IntegralForm T (n+m) (p*q) := by
  refine ⟨hp.degree.mul hq.degree, ?_⟩
  calc
    _ = transport T p*q + p*transport T q := by simp only [transport, pderiv_mul]; ring
    _ = 0 := by rw [hp.killed, hq.killed]; ring

lemma scale (hp : IntegralForm T n p) (c : ℝ) : IntegralForm T n (C c * p) := by
  simpa only [zero_add] using (const T c).mul hp

lemma pow (hp : IntegralForm T n p) (m : ℕ) : IntegralForm T (n*m) (p^m) := by
  induction m with
  | zero => simpa using one T
  | succ m ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hp

lemma sum {I : Type} (s : Finset I) (f : I → Poly)
    (hf : ∀ i ∈ s, IntegralForm T n (f i)) : IntegralForm T n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero T n
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

lemma ne_zero {φ : Poly →ₐ[ℝ] RatFunc ℝ} (hp : IntegralForm T n p)
    (hφ : Faithful T φ) (hn : p ≠ 0) : φ p ≠ 0 := fun e => hn (hφ p hp.degree hp.killed e)

lemma lift_eq {φ : Poly →ₐ[ℝ] RatFunc ℝ} (hp : IntegralForm T n p)
    (hq : IntegralForm T n q) (hφ : Faithful T φ) (he : φ p = φ q) : p = q := by
  have h := hp.sub hq
  exact sub_eq_zero.mp (hφ _ h.degree h.killed (by rw [map_sub, he, sub_self]))

end IntegralForm

def Ratios (T : Field3) (φ : Poly →ₐ[ℝ] RatFunc ℝ) (u : RatFunc ℝ) : Prop :=
  ∃ (n : ℕ) (f g : Poly), IntegralForm T n f ∧ IntegralForm T n g ∧ φ g ≠ 0 ∧
    u = φ f / φ g

lemma cut_const (φ : Poly →ₐ[ℝ] RatFunc ℝ) (c : ℝ) :
    φ (C c) = algebraMap ℝ (RatFunc ℝ) c :=
  φ.commutes c

lemma Ratios.const (T : Field3) (φ : Poly →ₐ[ℝ] RatFunc ℝ) (c : ℝ) :
    Ratios T φ (algebraMap ℝ (RatFunc ℝ) c) :=
  ⟨0, C c, 1, IntegralForm.const _ _, IntegralForm.one _, by simp, by rw [cut_const, map_one, div_one]⟩

def ratioField (T : Field3) (φ : Poly →ₐ[ℝ] RatFunc ℝ) :
    IntermediateField ℝ (RatFunc ℝ) where
  carrier := {u | Ratios T φ u}
  algebraMap_mem' := Ratios.const T φ
  zero_mem' := by simpa using Ratios.const T φ 0
  one_mem' := by simpa using Ratios.const T φ 1
  add_mem' := by
    rintro _ _ ⟨n,f,g,hf,hg,h₁,rfl⟩ ⟨m,p,q,hp,hq,h₂,rfl⟩
    refine ⟨n+m, f*q+g*p, g*q, (hf.mul hq).add (hg.mul hp), hg.mul hq,
      by rw [map_mul]; exact mul_ne_zero h₁ h₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ h₁ h₂]
  mul_mem' := by
    rintro _ _ ⟨n,f,g,hf,hg,h₁,rfl⟩ ⟨m,p,q,hp,hq,h₂,rfl⟩
    exact ⟨n+m,f*p,g*q,hf.mul hp,hg.mul hq,by rw [map_mul]; exact mul_ne_zero h₁ h₂,
      by rw [map_mul, map_mul, div_mul_div_comm]⟩
  inv_mem' := by
    rintro _ ⟨n,f,g,hf,hg,hg',rfl⟩
    by_cases h : φ f = 0
    · exact ⟨0,0,1,IntegralForm.zero _ _,IntegralForm.one _, by simp, by simp [h]⟩
    · exact ⟨n,g,f,hg,hf,h,by rw [inv_div]⟩

/-- Freely chosen homogeneous first integrals of equal degree on a common line. -/
structure Parameter (T : Field3) (φ : Poly →ₐ[ℝ] RatFunc ℝ) where
  degree : ℕ
  A : Poly
  B : Poly
  hA : IntegralForm T degree A
  hB : IntegralForm T degree B
  den : φ B ≠ 0
  gen : φ A / φ B = RatFunc.Luroth.generator (ratioField T φ)
  nonconstant : ratioField T φ ≠ ⊥

theorem parameter_exists {T : Field3} {φ : Poly →ₐ[ℝ] RatFunc ℝ} (hφ : Faithful T φ)
    {n : ℕ} {p q : Poly} (hp : IntegralForm T n p) (hq : IntegralForm T n q)
    (hn : q ≠ 0) (h : ∀ c : ℝ, p ≠ C c * q) : Nonempty (Parameter T φ) := by
  have hq' := hq.ne_zero hφ hn
  have hne : ratioField T φ ≠ ⊥ := by
    intro e
    have hm : φ p / φ q ∈ ratioField T φ := ⟨n,p,q,hp,hq,hq',rfl⟩
    rw [e, IntermediateField.mem_bot] at hm
    obtain ⟨c,hc⟩ := hm
    apply h c
    apply hp.lift_eq (hq.scale c) hφ
    rw [map_mul, cut_const, hc, div_mul_cancel₀ _ hq']
  have hgen : Ratios T φ (RatFunc.Luroth.generator (ratioField T φ)) :=
    RatFunc.Luroth.generator_mem (E := ratioField T φ)
  obtain ⟨m,A,B,hA,hB,hB',e⟩ := hgen
  exact ⟨⟨m,A,B,hA,hB,hB',e.symm,hne⟩⟩

theorem Parameter.parametrizes {T : Field3} {φ : Poly →ₐ[ℝ] RatFunc ℝ} (u : Parameter T φ)
    {n : ℕ} {p q : Poly} (hp : IntegralForm T n p) (hq : IntegralForm T n q)
    (hn : φ q ≠ 0) : ∃ r : RatFunc ℝ,
      φ p / φ q = Polynomial.aeval (φ u.A / φ u.B) r.num /
        Polynomial.aeval (φ u.A / φ u.B) r.denom := by
  have hm : φ p / φ q ∈ ratioField T φ := ⟨n,p,q,hp,hq,hn,rfl⟩
  obtain ⟨r,h⟩ := (RatFunc.Luroth.algEquiv u.nonconstant).surjective ⟨_,hm⟩
  refine ⟨r,?_⟩
  rw [u.gen]
  exact (congrArg Subtype.val h).symm.trans (RatFunc.Luroth.algEquiv_apply _ _)

lemma Parameter.transcendental {T : Field3} {φ : Poly →ₐ[ℝ] RatFunc ℝ} (u : Parameter T φ) :
    Transcendental ℝ (φ u.A / φ u.B) := by
  rw [u.gen]
  exact RatFunc.Luroth.transcendental_generator u.nonconstant

end Heat.Normal
