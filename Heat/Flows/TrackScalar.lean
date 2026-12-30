module

public import Heat.Flows.TrackPhysical
public import Heat.Flows.FixedSignal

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
variable {B U : Set Point} {a b : Scalar} {x : Point}
    {A H : Labels → Point} {W V : Labels → Labels}



open FiniteHeat Reduced Heat.Helmholtz
variable {E : Point → Point → Prop} {g : Scalar} {I : Set ℝ} {s t : ℝ} {u : ℝ → Scalar}

open Matrix Snapshot

lemma nonscalar (ho : IsOpen B) (hi : IsOpen I) (hc : IsPreconnected I)
    (hx : x ∈ B) (hu : ClassicalOn B I u) (hs : Spanning u I x)
    (c : ℝ) (he : ∀ t ∈ I, gradient (laplacian (u t)) x = c • gradient (u t) x) : False := by
  obtain ⟨s,hs,t,ht,hr⟩ := spanning_pair hs
  obtain ⟨d,_,hn,hz,_,_⟩ := Fixed.dual_pair hr
  let D := c • ContinuousLinearMap.id ℝ ℝ
  have hd (r) (h : r ∈ I) :
      HasDerivAt (Fixed.value u x d) (D (Fixed.value u x d r)) r := by
    apply (Fixed.value_deriv ho hi hu hx h d).congr_deriv
    rw [Fixed.value,Thermal.timeLap,he r h,smul_dotProduct]
    rfl
  obtain ⟨v,hv⟩ := evolve_unique D hi hc ht hd
  have h0 : v = 0 := by
    apply evolve_injective D t
    change evolve D v t = evolve D 0 t
    rw [← hv t ht,evolve,map_zero]
    exact hz
  apply hn
  change Fixed.value u x d s = 0
  rw [hv s hs,h0,evolve,map_zero]

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
