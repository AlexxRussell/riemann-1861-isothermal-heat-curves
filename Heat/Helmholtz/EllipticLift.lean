module

public import Heat.Helmholtz.EllipticLead

@[expose] public section

/-! Prolongation of the Codazzi identity forces spatial contact of order three. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

open Singular (Step Lead pairA pairB)
open Recovery (strand prior level same same_mem lower_grad modI)
open Umbilic (Vec)
variable {I : Ideal (germs p)} {n d : ℕ} {Z : Vec p} {v₀ : ℂ}

lemma top_H (h : Step M X Y Z n) (hl : Close (strand Z n) L N) (i : Fin 3) :
    Top Z n i (hess (emb p X.b) L L) (hess (emb p Y.b) N N)
      (Singular.part (Roots.ten (pairB X Y Z n)) (value L) (value L) i) := by
  simp only [hess_sum,G_emb,Singular.part,Singular.bil_sum]
  exact Top.sum fun j => Top.sum fun k =>
    ((Top.real (Singular.lead_Hess h.ordinary.last h.previous.last i j k)).right (hl k)).scale (hl j)

lemma top_dagger (h : Step M X Y Z n) (hx : Resonant X z) (hy : Resonant Y w)
    (he : ev p w = ev p z) (hf : ev p (phase Y w) = ev p (phase X z))
    (hk : ev p (defect X z) ≠ 0) :
    Singular.part (Roots.ten (pairB X Y Z n)) (value (ray X z)) (value (ray X z)) = 0 := by
  have ht := touch h hx.toBranch hy.toBranch he
  have hd := ht.defect_eq hx.toBranch hy.toBranch h.left h.right
  have hl := ht.ray_eq hx hy h.left hf
  funext i
  have hh := ((top_H h hl i).scale (cut_down hd)).add
    (Top.const (hl.remainder ht.snd hd))
  have hh' := hh.zero (hx.dagger h.left (hx.isRay h.left)) (hy.dagger h.right (hy.isRay h.right))
  rw [add_zero] at hh'
  exact (mul_eq_zero.mp hh').resolve_left hk

theorem lift (hx : Resonant X z) (hy : Resonant Y w)
    (he : ev p w = ev p z) (hf : ev p (phase Y w) = ev p (phase X z))
    (hk : ev p (defect X z) ≠ 0) : Singular.Lift M X Y := by
  intro Z n h
  obtain ⟨ha,hb⟩ := hx.force h.left h.kernel (top_dagger h hx hy he hf hk)
  exact h.finish (by rw [ha,hb,smul_zero,sub_zero]) hb

end Heat.Helmholtz.Elliptic
