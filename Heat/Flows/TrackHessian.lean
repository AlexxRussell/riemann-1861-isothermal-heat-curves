module

public import Heat.Flows.TrackPack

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


namespace Jet
variable {L : Pair (Poly p)} {u : Track p}

namespace HeatJet

lemma xx (h : HeatJet L u) (hg : L.Good) :
    contract L.xx (pack L u) = dx (dx u) := by
  rw [Pair.xx,add,scale,scale,unit,h.residual]
  exact (reconstruct L hg (dx (dx u)) (dx (dy u))).1

lemma xy (h : HeatJet L u) (hg : L.Good) :
    contract L.xy (pack L u) = dx (dy u) := by
  rw [Pair.xy,sub,scale,scale,unit,h.residual]
  exact (reconstruct L hg (dx (dx u)) (dx (dy u))).2

lemma yy (h : HeatJet L u) (hg : L.Good) :
    contract L.yy (pack L u) = dy (dy u) := by
  rw [Pair.yy,neg,add,add,add,scale,scale,scale,scale,h.xx hg,h.xy hg,unit,unit]
  exact (eq_neg_of_add_eq_zero_right h.across).symm

lemma horizontal (h : HeatJet L u) (hg : L.Good) :
    Fits e₁ (L.hess.horizontal act L.k) (pack L u) := by
  intro i hi
  fin_cases i
  · exact (unit (pack L u) 1).symm
  · exact (h.xx hg).symm
  · exact (h.xy hg).symm
  exact (hi rfl).elim

lemma vertical (h : HeatJet L u) (hg : L.Good) :
    Fits e₂ (L.hess.vertical act L.k) (pack L u) := by
  intro i hi
  fin_cases i
  · exact (unit (pack L u) 2).symm
  · exact (commute e₂ e₁ u).trans (h.xy hg).symm
  · exact (h.yy hg).symm
  exact (hi rfl).elim

end HeatJet

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
