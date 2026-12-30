module

public import Heat.Flows.FieldIntegrate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection

variable {R : Type} [CommRing R]


abbrev Four (R : Type) := Fin 4 → R
abbrev Table (R : Type) := Fin 4 → Four R
abbrev Rule (R : Type) := Labels → Table R → Four R → Four R

def unitRow (R : Type) [CommRing R] (i : Fin 4) : Four R := Pi.single i 1

structure Second (R : Type) where
  xx : Four R
  xy : Four R
  yy : Four R

namespace Second

variable (H : Second R) (d : Rule R)

def first (u : Four R) : Table R := ![unitRow R 1,H.xx,H.xy,u]
def second (v : Four R) : Table R := ![unitRow R 2,H.xy,H.yy,v]
def m : Four R := d e₁ (H.first 0) H.xy - d e₂ (H.second 0) H.xx
def n : Four R := d e₁ (H.first 0) H.yy - d e₂ (H.second 0) H.xy

def a := -H.xy 3
def b := H.xx 3
def c := -H.yy 3
def det := H.a^2 + H.b*H.c

def u (k : R) : Four R := k • (H.a • H.m d + H.b • H.n d)
def w (k : R) : Four R := k • (H.c • H.m d - H.a • H.n d)

def horizontal (k : R) : Table R := H.first (H.u d k)
def vertical (k : R) : Table R := H.second (H.w d k)

lemma solve (k : R) (hk : k * H.det = 1) :
    H.a • H.u d k + H.b • H.w d k = H.m d ∧
      H.c • H.u d k - H.a • H.w d k = H.n d := by
  constructor
  · calc
      _ = (k * H.det) • H.m d := by unfold u w det; module
      _ = _ := by rw [hk,one_smul]
  · calc
      _ = (k * H.det) • H.n d := by unfold u w det; module
      _ = _ := by rw [hk,one_smul]

end Second


end Connection
end Field
end Spectral
end Heat.Flows
