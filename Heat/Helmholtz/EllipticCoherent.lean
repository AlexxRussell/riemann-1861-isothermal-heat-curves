module

public import Heat.Helmholtz.EllipticTable

@[expose] public section

/-! The drift, defect numerator and anisotropy determinant are coherent polynomial tests. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

lemma Full.rad_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => rad (X p a) (z p a) :=
  (h.c 0 0).add (((Local.two P).mul hz).mul (h.d 0 0))

lemma Full.gap_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => gap (X p a) (z p a) :=
  (Local.two P).mul (hz.add (h.v 0 0))

lemma Full.coefA_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => coefA (X p a) (z p a) :=
  (h.u 1 0).add (((Local.two P).mul hz).mul (h.v 1 0))

lemma Full.coefB_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => coefB (X p a) (z p a) :=
  (h.u 0 1).add (((Local.two P).mul hz).mul (h.v 0 1))

lemma Full.dz_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => dz (X p a) (z p a) :=
  (hz.mul (h.coefA_local hz)).sub (h.coefB_local hz)

lemma Full.coupling_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => coupling (X p a) (z p a) :=
  (h.coefB_local hz).sub (((((Local.two P).neg).mul (h.v 0 0)).sub hz).mul (h.coefA_local hz))

lemma Full.torsion_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => torsion (X p a) (z p a) := by
  have ht := (Local.two P).mul hz
  have ha := (h.c 1 0).add (ht.mul (h.d 1 0))
  have hb := (h.c 0 1).add (ht.mul (h.d 0 1))
  exact (((Local.two P).mul (h.rad_local hz)).mul (h.coefA_local hz)).sub
    (((h.gap_local hz).mul (hb.sub (hz.mul ha))).add
      (((Local.two P).mul (h.d 0 0)).mul (h.dz_local hz)))

lemma Full.nv_local (h : Full X) (hz : Local z) :
    Bundle (P:=P) fun p a => nv (X p a) (z p a) :=
  (Local.ofReal h.left).grad.add ((Local.ofReal h.right).grad.smul hz)

lemma Full.tv_local (h : Full X) (hz : Local z) :
    Bundle (P:=P) fun p a => tv (X p a) (z p a) :=
  (h.nv_local hz).cross (Local.ofReal h.right).grad

lemma Full.pv_local (h : Full X) (hz : Local z) :
    Bundle (P:=P) fun p a => pv (X p a) (z p a) := by
  have hb := (Local.ofReal h.right).grad
  have hn := h.nv_local hz
  exact (hb.smul (h.rad_local hz)).sub (hn.smul (hn.dot hb))

lemma Full.form_local (h : Full X) (hz : Local z) (ha : Bundle A) (hb : Bundle B) :
    Local (P:=P) fun p a => form (X p a) (z p a) (A p a) (B p a) :=
  ((Local.ofReal h.left).hess ha hb).add (hz.mul ((Local.ofReal h.right).hess ha hb))

lemma Full.test_local (h : Full X) (hz : Local z) :
    Local (P:=P) fun p a => test (X p a) (z p a) := by
  have hp := h.pv_local hz
  have ht := h.tv_local hz
  have hw := h.rad_local hz
  have hg := h.gap_local hz
  have ha := (hg.mul ((h.form_local hz hp hp).sub (hw.mul (h.form_local hz ht ht)))).add
    ((ht.dot ht).sq.mul (h.dz_local hz))
  have hb := hg.mul ((h.form_local hz hp ht).add (h.form_local hz ht hp))
  exact ha.sq.add (hw.mul hb.sq)

end Heat.Helmholtz.Elliptic
