module

public import Heat.Flows.ConnectionPair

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

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}



variable {F : Family} {G : Poly p}

lemma Entries.zero (p : Labels) : Entries p 0 0 := fun _ => Presented.zero p
lemma Entries.neg (h : Entries p r a) : Entries p (-r) (-a) := fun j => (h j).neg
lemma Entries.add (h : Entries p r a) (k : Entries p s b) : Entries p (r+s) (a+b) :=
  fun j => (h j).add (k j)
lemma Entries.scale (h : Entries p r a) (hf : Presented p F G) : Entries p (F • r) (G • a) :=
  fun j => hf.mul (h j)

namespace Connection

lemma unit_entry (p : Labels) (i : Fin 4) :
    Entries p (unitRow Family i) (unitRow (Poly p) i) := by
  intro j
  by_cases he : j = i
  · subst j
    simp only [unitRow,Pi.single_eq_same]
    exact Presented.one p
  simp only [unitRow,Pi.single_eq_of_ne he]
  exact Presented.zero p

structure Represents (p : Labels) (L : Pair Family) (A : Pair (Poly p)) : Prop where
  da : Presented p L.da A.da
  db : Presented p L.db A.db
  dc : Presented p L.dc A.dc
  dd : Presented p L.dd A.dd
  la : Presented p L.la A.la
  lb : Presented p L.lb A.lb
  lc : Presented p L.lc A.lc
  ld : Presented p L.ld A.ld
  k : Presented p L.k A.k
  z : Presented p L.z A.z

structure ShowsSecond (p : Labels) (H : Second Family) (B : Second (Poly p)) : Prop where
  xx : Entries p H.xx B.xx
  xy : Entries p H.xy B.xy
  yy : Entries p H.yy B.yy

variable {L : Pair Family} {A : Pair (Poly p)} {H : Second Family} {B : Second (Poly p)}


lemma Represents.hess (h : Represents p L A) : ShowsSecond p L.hess A.hess := by
  have hr := h.k.mul (h.la.sub (h.lb.mul h.db))
  have hs := h.k.mul (h.lb.mul h.da)
  have hm : Entries p L.residual A.residual :=
    (((unit_entry p 0).scale h.z).sub ((unit_entry p 1).scale h.lc)).sub
      ((unit_entry p 2).scale h.ld)
  have hu : Entries p L.xx A.xx := (hm.scale hr).add ((unit_entry p 3).scale h.lb)
  have hv : Entries p L.xy A.xy := (hm.scale hs).sub ((unit_entry p 3).scale h.la)
  exact ⟨hu,hv,((((hu.scale h.da).add (hv.scale h.db)).add
    ((unit_entry p 1).scale h.dc)).add ((unit_entry p 2).scale h.dd)).neg⟩


end Connection
end Field
end Spectral
end Heat.Flows
