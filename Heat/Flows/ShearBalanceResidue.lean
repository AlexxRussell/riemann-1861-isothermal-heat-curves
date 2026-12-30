module

public import Heat.Flows.ShearBalanceHigher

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

def r3 (P : Table K) :=
  P.l*(-8*P.g₂+2*P.j₂)

def r4 (P : Table K) :=
  P.l*(-7*P.g₃+P.j₃)+
    P.m*(-6*P.g₂+2*P.j₂)

def r5 (P : Table K) :=
  P.l*(-6*P.g₄)+
    P.m*(-5*P.g₃+P.j₃)+
    P.d*(2*P.g₂-P.j₂)+P.n*(-6*P.g₂+3*P.j₂)

def r6 (S : Frame K) (P : Table K) :=
  P.l*(-5*P.g₅ S-P.j₅ S)+
    P.m*(-4*P.g₄)+
    P.d*(2*P.g₃-P.j₃)+P.n*(-5*P.g₃+2*P.j₃)+
    W S P.o (-2) (P.g₂-P.j₂)

def r7 (S : Frame K) (P : Table K) :=
  P.l*(-4*P.g₆-2*P.j₆ S)+
    P.m*(-3*P.g₅ S-P.j₅ S)+
    P.d*(2*P.g₄-P.j₄)+P.n*(-4*P.g₄+P.j₄)+
    W S P.o (-1) (P.g₃-P.j₃)

def r8 (S : Frame K) (P : Table K) :=
  P.l*(-3*P.g₇ S-3*P.j₇ S)+
    P.m*(-2*P.g₆-2*P.j₆ S)+
    P.d*(2*P.g₅ S-P.j₅ S)+P.n*(-3*P.g₅ S)+
    W S P.o 0 (P.g₄-P.j₄)

def r9 (S : Frame K) (P : Table K) :=
  P.l*(-2*P.g₈-4*P.j₈)+
    P.m*(-P.g₇ S-3*P.j₇ S)+
    P.d*(2*P.g₆-P.j₆ S)+P.n*(-2*P.g₆-P.j₆ S)+
    W S P.o 1 (P.g₅ S-P.j₅ S)

def r10 (S : Frame K) (P : Table K) :=
  P.m*(-4*P.j₈)+
    P.d*(2*P.g₇ S-P.j₇ S)+P.n*(-P.g₇ S-2*P.j₇ S)+
    W S P.o 2 (P.g₆-P.j₆ S)

def r11 (S : Frame K) (P : Table K) :=
  P.d*(2*P.g₈-P.j₈)+P.n*(-3*P.j₈)+
    W S P.o 3 (P.g₇ S-P.j₇ S)

def r12 (S : Frame K) (P : Table K) :=
  W S P.o 4 (P.g₈-P.j₈)

end Table

end Exceptional
end Shear
end Moving
end Heat.Flows
