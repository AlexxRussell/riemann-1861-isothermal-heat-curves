module

public import Heat.Flows.TrackMotion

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
variable {u w : Track p} {r s : GermRow p} {z : Four (Track p)} {T S : GermTable p}

def Fits (v : Labels) (T : GermTable p) (z : Four (Track p)) :=
  ∀ i, i ≠ 3 → partialAt v (z i) = contract (T i) z

def Fills (v : Labels) (T : GermTable p) (z : Four (Track p)) :=
  ∀ i, partialAt v (z i) = contract (T i) z

lemma Fits.mixed (h : Fits e₁ T z) (k : Fits e₂ S z) {i : Fin 4} (hi : i ≠ 3)
    (hb : curvature T S i = 0) :
    operate (S i 3) (changeBy e₁ T z 3) = operate (T i 3) (changeBy e₂ S z 3) := by
  have he := commute e₁ e₂ (z i)
  rw [k i hi,h i hi,last e₁ T z _ h,last e₂ S z _ k] at he
  rw [curvature,sub_eq_zero] at hb
  rw [hb] at he
  exact add_left_cancel he

lemma Fills.rule (h : Fills v T z) (r : GermRow p) :
    partialAt v (contract r z) = contract (act v T r) z := by
  rw [last v T z r (fun i _ => h i),changeBy,h 3,sub_self,map_zero,add_zero]

lemma Fills.kills (h : Fills e₁ T z) (k : Fills e₂ S z) (w : Words) :
    contract (extendG T S w) z = 0 := by
  induction w with
  | nil =>
    rw [extendG,curvature,sub,← h.rule,← k.rule,← k 3,← h 3,commute,sub_self]
  | cons b w ih =>
    cases b
    · change contract (act e₁ T (extendG T S w)) z = 0
      rw [← h.rule,ih,map_zero]
    change contract (act e₂ S (extendG T S w)) z = 0
    rw [← k.rule,ih,map_zero]

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
