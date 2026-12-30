module

public import Heat.Helmholtz.RationalShadow

@[expose] public section

/-! A frame built from the known first spatial jets contributes no leading term when the Hessian is differentiated. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {X : Collection p} {x : Ω} {v : ThirdIndex → ℝ} {y z : ℝ}
  {L M : Fin 3 → Batch p} {R S : Cube}

open Singular (seed bil)
variable {A B : ∀ x, Umbilic.Vec (p x)}

def Watch (s : I → Batch p) (A : ∀ x, Umbilic.Vec (p x)) :=
  ∀ i, Jet s 1 (fun x => A x i)

lemma Watch.dot (ha : Watch s A) (hb : Watch s B) : Jet s 1 (fun x => A x ⬝ᵥ B x) := by
  convert Jet.sum (fun i => (ha i).mul (hb i)) using 1
  funext x
  simp only [dotProduct,Finset.sum_apply,Pi.mul_apply]

lemma Watch.sub (ha : Watch s A) (hb : Watch s B) :
    Watch s (fun x => A x-B x) := fun i => (ha i).sub (hb i)

lemma Watch.smul (ha : Watch s A) (hf : Jet s 1 f) :
    Watch s (fun x => f x • A x) := fun i => hf.mul (ha i)

lemma Watch.cross (ha : Watch s A) (hb : Watch s B) :
    Watch s (fun x => A x ⨯₃ B x) := by
  intro i
  fin_cases i
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

lemma Visible.field (h : Visible s n X) : Watch s (fun x => (X.model x).field) :=
  Watch.cross (A:=fun x => Line.grad (X.a x)) (B:=fun x => Line.grad (X.b x))
    h.left.lower h.right.lower

lemma Cubic.shadow (hf : Cubic s (third X) x v f R) (ha : Watch s A) (hb : Watch s B)
    (i : Fin 3) : Shadow s X x v i (fun t => Umbilic.H (f t) (A t) (B t))
    (bil (R i) (seed (A x)) (seed (B x))) := by
  have hh (j k : Fin 3) : Shadow s X x v i (d j (d k f)) (R i j k) :=
    ⟨((hf.base.lower k).lower j).base,hf.top i j k⟩
  rw [Singular.bil_sum]
  convert Shadow.sum (fun j => Shadow.sum fun k => ((hh j k).right (hb k)).left (ha j)) using 1
  funext t
  simp only [Singular.H_eq,Finset.sum_apply,Pi.mul_apply,d]
  rfl

end Heat.Helmholtz.Rational
