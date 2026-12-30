module

public import Heat.Flows.ShearWeightZero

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
namespace Table

def j₂ (P : Table K) := -3*P.l^2
def j₃ (P : Table K) := -4*P.l*P.m-P.t
def j₄ (P : Table K) := P.d*P.l-3*P.l*P.n-P.m^2-P.z
def j₅ (S : Frame K) (P : Table K) := P.d*P.m+P.i+W S P.o (-1) P.l-P.m*P.n
def j₆ (S : Frame K) (P : Table K) := P.d*P.n+P.j+D S P.m
def j₇ (S : Frame K) (P : Table K) := P.k+W S P.o 1 P.n
def j₈ (P : Table K) := P.L

def jsum (S : Frame K) (x : K) (P : Table K) :=
  P.j₂*x^2+P.j₃*x^3+P.j₄*x^4+P.j₅ S*x^5+
    P.j₆ S*x^6+P.j₇ S*x^7+P.j₈*x^8

def g₂ (P : Table K) := -3*P.l^2/4
def g₃ (P : Table K) := -P.l*P.m/2+P.t
def g₄ (P : Table K) := -P.l*P.n/2+P.z
def g₅ (S : Frame K) (P : Table K) := -P.d*P.m/2-P.i+W S P.o (-1) P.l/2
def g₆ (P : Table K) := -P.d^2/4-P.d*P.n/2-P.j
def g₇ (S : Frame K) (P : Table K) := -W S P.o 1 P.d/2-P.k
def g₈ (P : Table K) := -P.L

def gsum (S : Frame K) (x : K) (P : Table K) :=
  P.g₂*x^2+P.g₃*x^3+P.g₄*x^4+P.g₅ S*x^5+
    P.g₆*x^6+P.g₇ S*x^7+P.g₈*x^8

end Table

end Exceptional
end Shear
end Moving
end Heat.Flows
