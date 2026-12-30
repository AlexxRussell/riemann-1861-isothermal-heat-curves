module

public import Heat.Flows.ConnectionFrozen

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


open Matrix

def fstTable (M N : Law) (p : Labels) (u : RealRow) : RealTable :=
  Matrix.of ((frozen M N p).hess.first u)

def sndTable (M N : Law) (p : Labels) (w : RealRow) : RealTable :=
  Matrix.of ((frozen M N p).hess.second w)

lemma fst_symbol {r : PolyRow} {u : RealRow} (M N : Law) (hp : Main r p 3 u) :
    SymbolAt ((build M N).hess.first r) p (fstTable M N p u) := by
  intro i
  fin_cases i
  · exact main_unit 1 p
  · exact main_xx M N p
  · exact main_xy M N p
  exact hp

lemma snd_symbol {r : PolyRow} {w : RealRow} (M N : Law) (hp : Main r p 3 w) :
    SymbolAt ((build M N).hess.second r) p (sndTable M N p w) := by
  intro i
  fin_cases i
  · exact main_unit 2 p
  · exact main_xy M N p
  · exact main_yy M N p
  exact hp

lemma Regular.main_m (h : Regular M N p) :
    ∃ x, Main ((build M N).hess.m move) p 3 x := by
  have ht := fst_symbol M N (Main.zero p 3)
  have hs := snd_symbol M N (Main.zero p 3)
  have hx := h.represents.hess.xy.top e₁ ht (main_xy M N p)
    (Eventually.of_forall fun q => ⟨_,main_xy M N q⟩)
  have hy := h.represents.hess.xx.top e₂ hs (main_xx M N p)
    (Eventually.of_forall fun q => ⟨_,main_xx M N q⟩)
  exact ⟨_,leading_sub hx hy⟩

lemma Regular.main_n (h : Regular M N p) :
    ∃ x, Main ((build M N).hess.n move) p 3 x := by
  have ht := fst_symbol M N (Main.zero p 3)
  have hs := snd_symbol M N (Main.zero p 3)
  have hx := h.represents.hess.yy.top e₁ ht (main_yy M N p)
    (Eventually.of_forall fun q => ⟨_,main_yy M N q⟩)
  have hy := h.represents.hess.xy.top e₂ hs (main_xy M N p)
    (Eventually.of_forall fun q => ⟨_,main_xy M N q⟩)
  exact ⟨_,leading_sub hx hy⟩


end Connection
end Field
end Spectral
end Heat.Flows
