module

public import Heat.Flows.ReducedSymbol

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Coeff

def frozen (A B : Coeff p) (k f : germs p) :=
  B.a*A.applyOp k (X (X f)) + B.b*A.applyOp k (X (Y f)) +
  B.c*A.applyOp k (X f) + B.d*A.applyOp k (Y f)

def terms (A B : Coeff p) (k : germs p) : Raw p :=
  ⟨A.left B.a,A.right k B.a+A.left B.b,A.right k B.b,
    A.applyOp k B.a+A.left B.c,A.applyOp k B.b+A.right k B.c+A.left B.d,A.right k B.d,
    A.applyOp k B.c,A.applyOp k B.d⟩

lemma composition (A B : Coeff p) (k f : germs p) :
    A.applyOp k (B.op f) = A.frozen B k f + (A.terms B k).act f := by
  rw [op]
  simp only [add,product,frozen,terms,Raw.act,yx]
  ring

lemma cancel (A B : Coeff p) (f : germs p) :
    A.frozen B 1 f = B.frozen A 0 f+B.op (Y (Y f)) := by
  simp only [frozen,applyOp,op,yx]
  ring

def bracket (A B : Coeff p) := (A.terms B 1).minus (B.terms A 0)

theorem commutator (A B : Coeff p) (f : germs p) :
    A.transverse (B.op f) - B.op (A.transverse f) = (A.bracket B).act f := by
  have h := A.composition B 1 f
  have k := B.composition A 0 f
  have e := B.add 0 (A.op f) (Y (Y f))
  simp only [applyOp,zero_mul,one_mul,add_zero] at h k e
  rw [transverse,transverse,e,h,k,bracket,Raw.minus_act,cancel]
  ring

end Coeff

end Reduced
end Heat.Flows
