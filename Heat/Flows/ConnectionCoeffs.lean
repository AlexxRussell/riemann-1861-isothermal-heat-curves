module

public import Heat.Flows.ConnectionRepresents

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

variable {L : Pair Family} {A : Pair (Poly p)} {H : Second Family} {B : Second (Poly p)}


lemma ShowsSecond.first (h : ShowsSecond p H B) {r a} (hr : Entries p r a) :
    Coeffs p (H.first r) (B.first a) := by
  intro i
  fin_cases i
  · exact unit_entry p 1
  · exact h.xx
  · exact h.xy
  exact hr

lemma ShowsSecond.second (h : ShowsSecond p H B) {r a} (hr : Entries p r a) :
    Coeffs p (H.second r) (B.second a) := by
  intro i
  fin_cases i
  · exact unit_entry p 2
  · exact h.xy
  · exact h.yy
  exact hr

lemma ShowsSecond.m (h : ShowsSecond p H B) : Entries p (H.m move) (B.m act) :=
  (h.xy.move_row (h.first (Entries.zero p)) e₁).sub (h.xx.move_row (h.second (Entries.zero p)) e₂)

lemma ShowsSecond.n (h : ShowsSecond p H B) : Entries p (H.n move) (B.n act) :=
  (h.yy.move_row (h.first (Entries.zero p)) e₁).sub (h.xy.move_row (h.second (Entries.zero p)) e₂)

lemma Represents.horizontal (h : Represents p L A) :
    Coeffs p (L.hess.horizontal move L.k) (A.hess.horizontal act A.k) :=
  h.hess.first (((h.hess.m.scale (h.hess.xy 3).neg).add
    (h.hess.n.scale (h.hess.xx 3))).scale h.k)

lemma Represents.vertical (h : Represents p L A) :
    Coeffs p (L.hess.vertical move L.k) (A.hess.vertical act A.k) :=
  h.hess.second (((h.hess.m.scale (h.hess.yy 3).neg).sub
    (h.hess.n.scale (h.hess.xy 3).neg)).scale h.k)


end Connection
end Field
end Spectral
end Heat.Flows
