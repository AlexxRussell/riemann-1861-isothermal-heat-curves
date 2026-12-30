module

public import Heat.Flows.ConnectionSymbol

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

open Reduced
variable {M N : Law}


lemma val_a (M N : Law) (p : Labels) :
    (build M N).hess.a p = Polynomial.C (N.a p) := by
  change (-(build M N).xy 3) p = _
  rw [Pair.last_xy,neg_neg]
  rfl

lemma val_b (M N : Law) (p : Labels) :
    (build M N).hess.b p = Polynomial.C (N.b p) := by
  change (build M N).xx 3 p = _
  rw [Pair.last_xx]
  rfl

lemma val_c (M N : Law) (p : Labels) :
    (build M N).hess.c p = Polynomial.C (-(-M.a p*N.b p + M.b p*N.a p)) := by
  change (-(build M N).yy 3) p = _
  rw [Pair.last_yy]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.mul_apply,build,lift,map_neg,map_mul,map_add]

lemma val_k (M N : Law) (p : Labels) :
    (build M N).k p = Polynomial.C ((disc M N p)⁻¹) := rfl

def hor (M N : Law) := (build M N).hess.horizontal move (build M N).k
def ver (M N : Law) := (build M N).hess.vertical move (build M N).k

lemma Regular.hor (h : Regular M N p) :
    ∃ x, SymbolAt (Connection.hor M N) p (fstTable M N p x) := by
  obtain ⟨m,hm⟩ := h.main_m
  obtain ⟨n,hn⟩ := h.main_n
  exact ⟨_,fst_symbol _ _ (((hm.scale (val_a M N p)).add
    (hn.scale (val_b M N p))).scale (val_k M N p))⟩

lemma Regular.ver (h : Regular M N p) :
    ∃ y, SymbolAt (Connection.ver M N) p (sndTable M N p y) := by
  obtain ⟨m,hm⟩ := h.main_m
  obtain ⟨n,hn⟩ := h.main_n
  exact ⟨_,snd_symbol _ _ (((hm.scale (val_c M N p)).sub
    (hn.scale (val_a M N p))).scale (val_k M N p))⟩


end Connection
end Field
end Spectral
end Heat.Flows
