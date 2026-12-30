module

public import Heat.Helmholtz.RationalVision

@[expose] public section

/-! On a resonant but nonintegrable branch the null Codazzi projection kills the last possible probe. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

open Elliptic (Q emb G ev)

variable {w : Batch p} {F G' T : ComplexBatch p} {X : Collection p}

variable {L M : ∀ x, Elliptic.V (p x)} {Z : ComplexBatch p}

variable {x : Ω} {v : ThirdIndex → ℝ} {y z : ℂ}

lemma Cubic.vision {R : Cube} (hf : Cubic s (third X) x v f R) (hw : Scale s 1 w)
    (hl : CFrame s 1 w L) (hm : CFrame s 1 w M) (i : Fin 3) :
    Vision s X x v i w (fun t => Elliptic.hess (emb (p t) (f t)) (L t) (M t))
      (Singular.part (Roots.ten R) (Elliptic.value (L x)) (Elliptic.value (M x)) i) := by
  have hh (j k : Fin 3) : Shadow s X x v i (d j (d k f)) (R i j k) :=
    ⟨((hf.base.lower k).lower j).base,hf.top i j k⟩
  convert Vision.sum (fun j => Vision.sum fun k =>
    (hh j k).complex ((hl j).mul (hm k) hw)) using 1
  · funext t
    simp only [Elliptic.hess_sum,Elliptic.G_emb,Finset.sum_apply,Pi.mul_apply,d,embB]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [Singular.part,Singular.bil_sum,Roots.ten,Roots.mat,Roots.vec,
    Elliptic.value,Pi.mul_apply,map_mul]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem Branches.sound (h : Branches X Z) (r : Visible s 3 X) : Sound s X := by
  intro x v hv
  apply (h.resonant x).force (X.system x) (r.kernel hv)
  funext i
  have ht := (r.last_probe x v).vision ((h.scale r).le (by decide)) (h.ray r) (h.ray r) i
  exact ht.kill hv h.unit (h.dagger r)

end Heat.Helmholtz.Rational
