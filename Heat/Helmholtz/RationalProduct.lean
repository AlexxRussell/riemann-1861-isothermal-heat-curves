module

public import Heat.Helmholtz.RationalTrace

@[expose] public section

/-! The leading trace of a product includes the two first-gradient contractions from the Bochner identity. -/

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

lemma leading_product {r : ℝ} (hf : Known (readAt p) s f) (hg : Jet s 1 g)
    (h : Lead (readAt p) s u x v (d i f) r) :
    Lead (readAt p) s u x v (d i (f*g)) (readAt p x g * r) := by
  rw [d_mul,mul_comm (readAt p x g)]
  have he := (h.right hg.base).add (hf.mul (hg.lower i).base).lead
  rwa [add_zero] at he

lemma Trace.mul (hf : Trace s u x v f H T) (hg : Trace s u x v g K U) :
    Trace s u x v (f*g)
      (fun i j => readAt p x g * H i j + readAt p x f * K i j)
      (fun i => readAt p x g*T i + readAt p x f*U i +
        2*(crossTerm x g H i + crossTerm x f K i)) := by
  refine ⟨hf.first.mul hg.first,?_,fun i j => ?_,fun i => ?_⟩
  · rw [lap_mul]
    exact ((hf.lap.mul hg.first.base).add (hf.first.base.mul hg.lap)).add
      (Known.two.mul (hf.first.gram hg.first).base)
  · rw [d_mul,d_add,mul_comm f (d j g)]
    exact (leading_product (hf.first.lower j).base hg.first (hf.second i j)).add
      (leading_product (hg.first.lower j).base hf.first (hg.second i j))
  rw [lap_mul,d_add,d_add,mul_comm f (Rational.lap g),mul_comm (2 : Batch p)]
  have h₂ : Jet s 1 2 := Jet.fixed Known.two (d_const p (fun _ => 2)) _
  have he := leading_product (hf.first.gram hg.first).base h₂ (hf.gram hg i)
  rw [map_ofNat] at he
  exact ((leading_product hf.lap hg.first (hf.third i)).add
    (leading_product hg.lap hf.first (hg.third i))).add he

end Heat.Helmholtz.Rational
