module

public import Heat.Flows.FlatIdentity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}


def Xlaw (L : Coeff p) : Raw p :=
  ⟨L.a,L.b,0,X L.a+L.c,X L.b+L.d,0,X L.c,X L.d⟩

def Ylaw (L : Coeff p) : Raw p :=
  ⟨0,L.a,L.b,Y L.a,Y L.b+L.c,L.d,Y L.c,Y L.d⟩

def first (D L : Coeff p) := (Xlaw L).normalize D
def second (D L : Coeff p) := (Ylaw L).normalize D

namespace System
variable {S : System p} {t : ℝ}


lemma Normal.first (hn : S.Normal D L t) :
    S.residual (first D L) (basis p 0) = scalar p t • basis p 1 := by
  have he : S.raw (Xlaw L) (basis p 0) = S.dx (S.op L (basis p 0)) := by
    simp only [raw,Xlaw,op,dx_add,dx_scale]
    module
  rw [Flat.first,normalization,he,hn.dd,hn.ll,dx_scale,hn.x]
  simp [X,dx]

lemma Normal.second (hn : S.Normal D L t) :
    S.residual (second D L) (basis p 0) = scalar p t • basis p 2 := by
  have hx : S.dy (S.dx (S.dx (basis p 0))) = S.dx (S.dy (S.dx (basis p 0))) := by
    rw [hn.x]
    exact hn.commute 1 (by decide)
  have hy : S.dy (S.dx (S.dy (basis p 0))) = S.dx (S.dy (S.dy (basis p 0))) := by
    rw [hn.y]
    exact hn.commute 2 (by decide)
  have he : S.raw (Ylaw L) (basis p 0) = S.dy (S.op L (basis p 0)) := by
    simp only [raw,Ylaw,op,dy_add,dy_scale,hx,hy,hn.commute 0 (by decide)]
    module
  rw [Flat.second,normalization,he,hn.dd,hn.ll,dy_scale,hn.y]
  simp [Y,dx]

end System
end Flat
end Reduced
end Heat.Flows
