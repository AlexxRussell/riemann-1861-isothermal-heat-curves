module

public import Heat.Flows.ReducedCoherent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : ∀ z, Coeff z} {A B : ∀ z, Raw z} {R : ∀ z, Residual z} {u v : Family}


structure Smooth (p : Labels) (D : ∀ z, Coeff z) : Prop where
  a : Coherent p (fun z => (D z).a)
  b : Coherent p (fun z => (D z).b)
  c : Coherent p (fun z => (D z).c)
  d : Coherent p (fun z => (D z).d)

structure SmoothRaw (p : Labels) (A : ∀ z, Raw z) : Prop where
  xxx : Coherent p (fun z => (A z).xxx)
  xxy : Coherent p (fun z => (A z).xxy)
  xyy : Coherent p (fun z => (A z).xyy)
  xx : Coherent p (fun z => (A z).xx)
  xy : Coherent p (fun z => (A z).xy)
  yy : Coherent p (fun z => (A z).yy)
  x : Coherent p (fun z => (A z).x)
  y : Coherent p (fun z => (A z).y)

structure SmoothResidual (p : Labels) (R : ∀ z, Residual z) : Prop where
  r : Coherent p (fun z => (R z).r)
  s : Coherent p (fun z => (R z).s)
  m : Coherent p (fun z => (R z).m)
  n : Coherent p (fun z => (R z).n)
  u : Coherent p (fun z => (R z).u)
  v : Coherent p (fun z => (R z).v)

lemma Smooth.applyOp (h : Smooth p D) (hu : Coherent p u) (hv : Coherent p v) :
    Coherent p (fun z => (D z).applyOp (u z) (v z)) := by
  have hx := hv.derivative e₁
  have hy := hv.derivative e₂
  exact ((((h.a.mul (hx.derivative e₁)).add (h.b.mul (hy.derivative e₁))).add
    (h.c.mul hx)).add (h.d.mul hy)).add (hu.mul (hy.derivative e₂))

lemma Smooth.left (h : Smooth p D) (hv : Coherent p v) :
    Coherent p (fun z => (D z).left (v z)) :=
  ((Coherent.two.mul h.a).mul (hv.derivative e₁)).add (h.b.mul (hv.derivative e₂))

lemma Smooth.right (h : Smooth p D) (hu : Coherent p u) (hv : Coherent p v) :
    Coherent p (fun z => (D z).right (u z) (v z)) :=
  (h.b.mul (hv.derivative e₁)).add ((Coherent.two.mul hu).mul (hv.derivative e₂))

lemma Smooth.terms (h : Smooth p D) (k : Smooth p L) (hu : Coherent p u) :
    SmoothRaw p (fun z => (D z).terms (L z) (u z)) :=
  ⟨h.left k.a,(h.right hu k.a).add (h.left k.b),h.right hu k.b,
    (h.applyOp hu k.a).add (h.left k.c),((h.applyOp hu k.b).add (h.right hu k.c)).add
      (h.left k.d),h.right hu k.d,h.applyOp hu k.c,h.applyOp hu k.d⟩

lemma SmoothRaw.minus (h : SmoothRaw p A) (k : SmoothRaw p B) :
    SmoothRaw p (fun z => (A z).minus (B z)) :=
  ⟨h.xxx.sub k.xxx,h.xxy.sub k.xxy,h.xyy.sub k.xyy,h.xx.sub k.xx,h.xy.sub k.xy,
    h.yy.sub k.yy,h.x.sub k.x,h.y.sub k.y⟩

lemma SmoothRaw.normalize (h : SmoothRaw p A) (k : Smooth p D) :
    SmoothResidual p (fun z => (A z).normalize (D z)) :=
  ⟨h.xxx.sub (h.xyy.mul k.a),h.xxy.sub (h.xyy.mul k.b),
    (h.xx.sub (h.xyy.mul ((k.a.derivative e₁).add k.c))).sub (h.yy.mul k.a),
    (h.xy.sub (h.xyy.mul ((k.b.derivative e₁).add k.d))).sub (h.yy.mul k.b),
    (h.x.sub (h.xyy.mul (k.c.derivative e₁))).sub (h.yy.mul k.c),
    (h.y.sub (h.xyy.mul (k.d.derivative e₁))).sub (h.yy.mul k.d)⟩

theorem Smooth.Rop (h : Smooth p D) (k : Smooth p L) :
    SmoothResidual p (fun z => (D z).Rop (L z)) :=
  ((h.terms k Coherent.one).minus (k.terms h Coherent.zero)).normalize h

end Reduced
end Heat.Flows
