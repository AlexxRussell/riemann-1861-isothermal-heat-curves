module

public import Heat.Helmholtz.RationalWatch

@[expose] public section

/-! On the persistent isotropy stratum, differentiation of both roundness equations kills the residual primary tensor. -/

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

lemma Visible.axis (h : Visible s 3 X) :
    Watch s (fun x => Singular.normal (X.model x)) := by
  have ha : Watch s (fun x => Line.grad ((X.model x).a)) := h.left.lower
  have hb : Watch s (fun x => Line.grad ((X.model x).b)) := h.right.lower
  exact ha.sub (hb.smul (X.chartV.jet h.left.down h.right.down h.V 0 0 (by decide)))

lemma Visible.tangent (h : Visible s 3 X) :
    Watch s (fun x => Singular.tangent (X.model x)) := by
  have hb : Watch s (fun x => Line.grad ((X.model x).b)) := h.right.lower
  exact (hb.smul (h.axis.dot h.axis)).sub (h.axis.smul (h.axis.dot hb))

lemma Visible.principal_symbol (h : Visible s 3 X) (x : Ω) (v : ThirdIndex → ℝ)
    (ha : Watch s A) (hb : Watch s B) (i : Fin 3) :
    Shadow s X x v i (fun t => Singular.principal (X.model t) (A t) (B t))
      (bil ((view v false-Singular.pivot (X.model x) • view v true) i)
        (seed (A x)) (seed (B x))) := by
  have hu := X.chartV.jet h.left.down h.right.down h.V 0 0 (by decide)
  have he := ((h.first_probe x v).shadow ha hb i).sub
    (((h.last_probe x v).shadow ha hb i).left hu)
  convert he using 1
  · rfl
  rw [show readAt p x (X.V 0 0) = Singular.pivot (X.model x) from rfl]
  simp only [Pi.sub_apply,Pi.smul_apply,Singular.bil_sum,smul_eq_mul,mul_sub,sub_mul,mul_assoc,
    Finset.sum_sub_distrib,Finset.mul_sum,mul_left_comm (Singular.pivot (X.model x))]

end Heat.Helmholtz.Rational
