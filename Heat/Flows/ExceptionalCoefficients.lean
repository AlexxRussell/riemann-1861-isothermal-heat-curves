module

public import Heat.Flows.ExceptionalAngular

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Exceptional
def u (S : Frame K) (x : K) := x^4*q S
def v (S : Frame K) (x : K) := x^4*S.A
def J (S : Frame K) (x : K) := x^4*S.h*S.P/2
def G (S : Frame K) (x : K) := x^8*S.L
def N (S : Frame K) (x : K) := x^4 • S.R

variable (S : Frame K) (x : K)

lemma n (t : K) : N S x t = x^4*S.R t := rfl

lemma split (t : K) : N S x t = x^4*D S t + u S x*E S t := by
  rw [n,r,u]; ring

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma tu : S.T (u S x) = 0 := by
  simp [u,Derivation.leibniz,h.tx,h.tq]

lemma eu : E S (u S x) = 4*u S x+x^4*η S := by
  rw [u,Derivation.leibniz,smul_eq_mul,smul_eq_mul,fourth,h.ex,η]
  ring

lemma transform : v S x = p S x*x^3+E S (u S x)-4*u S x := by
  rw [v,h.eu,p]; ring

lemma nj : N S x (J S x) = E S (u S x)*J S x+x^8*S.h*S.R S.P/2 := by
  rw [h.eu]
  simp only [n,J,Moving.half,Derivation.leibniz,smul_eq_mul,fourth,h.rx,h.rate,u]
  ring

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
