module

public import Heat.Flows.TrackSample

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
variable {R : Type} [CommRing R]

lemma reconstruct (L : Pair (Polynomial R)) (h : L.Good) (x y : Stream R) :
    let w := operate L.la x + operate L.lb y
    let t := operate L.s x - operate L.r y
    operate L.r w + operate L.lb t = x ∧ operate L.s w - operate L.la t = y := by
  have he (u : Stream R) : operate (L.la*L.r + L.lb*L.s) u = u := by
    rw [L.bezout h,operate,map_one]
    rfl
  dsimp only
  constructor
  · calc
      _ = operate (L.la*L.r + L.lb*L.s) x := by
        rw [map_add,map_sub,op_add,← op_mul,← op_mul,← op_mul,← op_mul,
          mul_comm L.r L.la,mul_comm L.r L.lb]
        abel
      _ = _ := he _
  calc
    _ = operate (L.la*L.r + L.lb*L.s) y := by
      rw [map_add,map_sub,op_add,← op_mul,← op_mul,← op_mul,← op_mul,
        mul_comm L.s L.la,mul_comm L.s L.lb]
      abel
    _ = _ := he _

variable {L : Pair (Poly p)} {u : Track p}

def dx (u : Track p) := partialAt e₁ u
def dy (u : Track p) := partialAt e₂ u

structure HeatJet (L : Pair (Poly p)) (u : Track p) : Prop where
  along : operate L.la (dx (dx u)) + operate L.lb (dx (dy u)) +
    operate L.lc (dx u) + operate L.ld (dy u) = operate L.z u
  across : operate L.da (dx (dx u)) + operate L.db (dx (dy u)) +
    operate L.dc (dx u) + operate L.dd (dy u) + dy (dy u) = 0

def pack (L : Pair (Poly p)) (u : Track p) : Four (Track p) :=
  ![u,dx u,dy u,operate L.s (dx (dx u)) - operate L.r (dx (dy u))]

lemma HeatJet.residual (h : HeatJet L u) : contract L.residual (pack L u) =
    operate L.la (dx (dx u)) + operate L.lb (dx (dy u)) := by
  rw [Pair.residual,sub,sub,scale,scale,scale,unit,unit,unit]
  change operate L.z u - operate L.lc (dx u) - operate L.ld (dy u) = _
  rw [← h.along]
  abel

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
