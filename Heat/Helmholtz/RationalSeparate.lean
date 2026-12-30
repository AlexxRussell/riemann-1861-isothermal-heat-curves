module

public import Heat.Helmholtz.RationalFixed

@[expose] public section

/-! Two differentiations along the normal separate the coefficients of the quadratic relation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

variable {F G : ℕ → ℕ → Batch p}

lemma separate {t : Batch p} (hv : Tangent s (normal X)) (ht : Known (readAt p) s t)
    (hr : Good (readAt p) (walk (normal X) t)) (hf : Fixed X f) (hg : Fixed X g)
    (hh : Fixed X h) (he : Known (readAt p) s (f+t*g+(t*t)*h)) :
    Known (readAt p) s f ∧ Known (readAt p) s g ∧ Known (readAt p) s h := by
  have hd : Known (readAt p) s (g+t*(2*h)) := by
    apply (ht.walk_of hv).cancel hr
    have hk := he.walk_of hv
    simp only [walk_add,walk_mul,show walk (normal X) f = 0 from hf,
      show walk (normal X) g = 0 from hg, show walk (normal X) h = 0 from hh] at hk
    convert hk using 1
    ring
  have hH : Known (readAt p) s h := by
    apply Known.two.cancel (good_two p)
    apply (ht.walk_of hv).cancel hr
    have hk := hd.walk_of hv
    rw [walk_add,walk_mul,hg,fixed_two.mul hh,zero_add,mul_zero,add_zero] at hk
    exact hk
  have hG : Known (readAt p) s g := by simpa using hd.sub (ht.mul (Known.two.mul hH))
  exact ⟨by simpa using (he.sub ((ht.mul ht).mul hH)).sub (ht.mul hG),hG,hH⟩

lemma separate_quad (h : Visible s 4 X) (hv : Tangent s (normal X)) (hf : Chart X.a X.b F)
    (hg : Chart X.a X.b G) (he : Prefix s 3 (quad X F G)) :
    Prefix s 3 (contract (X.C 0 0) (X.D 0 0) 0 F) ∧
    Prefix s 3 (contract (X.U 0 0) (X.V 0 0) 1 F + contract (X.C 0 0) (X.D 0 0) 0 G) ∧
    Prefix s 3 (contract (X.U 0 0) (X.V 0 0) 1 G) := by
  rw [quad_eq] at he
  have hc := X.chartC.fixed 0 0
  have hd := X.chartD.fixed 0 0
  have hu := X.chartU.fixed 0 0
  have hw := X.chartV.fixed 0 0
  have hh (i j : ℕ) (hij : i+j ≤ 3) := separate hv (h.right.gram h.right).base X.rate
    (hf.contracts hc hd fixed_zero i j)
    ((hf.contracts hu hw fixed_one i j).add (hg.contracts hc hd fixed_zero i j))
    (hg.contracts hu hw fixed_one i j) (he i j hij)
  exact ⟨fun i j hij => (hh i j hij).1,fun i j hij => (hh i j hij).2.1,
    fun i j hij => (hh i j hij).2.2⟩

end Heat.Helmholtz.Rational
