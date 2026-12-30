module

public import Heat.Flows.ConnectionColumn
public import Heat.Flows.CyclicColumnWitness
public import Heat.Flows.SnapshotMarked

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

variable {B U : Set Point} {a b : Scalar} {x : Point}
    {A H : Labels → Point} {W V : Labels → Labels}



open Snapshot FiniteHeat Reduced Heat.Helmholtz
variable {l m : Scalar}

theorem witness (h : LineChart U a b A H W V) (hx : x ∈ U) (hu : U ⊆ B)
    (ch : Snapshot.Chart B l m)
    (he : ∀ y ∈ U, ∀ z ∈ U, fibres l m y z → fibres a b y z)
    (hn : ∀ᶠ q in 𝓝 (pair a b x), H q 2 ≠ 0)
    (hr : Regular (normalized H V) (evolution A W (normalized H V)) (pair a b x))
    (hs : Separates (normalized H V) (evolution A W (normalized H V)) (pair a b x)) :
    Marked B l m x := by
  obtain ⟨n,hle,c,hd,f,hi,hf⟩ := integrate hr hs
  obtain ⟨T,ho,hc,hx',ht⟩ := neighborhood_ball ((h.dom.eventually_mem hx).and
    ((Flat.labels h hx).continuousAt.eventually
      (hn.and (hr.near.and (eventually_eventually_nhds.mpr hf)))))
  have sub : T ⊆ U := fun _ hy => (ht _ hy).1
  have ch' := ch.restrict ho (sub.trans hu)
  have hh : Cyclic.ColumnOn T (arcs T l m) (Cyclic.companion c) (column a b f) := by
    refine ⟨fun y hy => pull_smooth h (sub hy) (ht y hy).2.2.2.self_of_nhds 2,?_,?_⟩
    · intro y hy z hz e
      have hh' : pair a b y = pair a b z :=
        he y (sub hy) z (sub hz) (fibre_includes y hy z hz e)
      rw [column,column,hh']
    intro y hy
    obtain ⟨hy',hn',hr',hf'⟩ := ht y hy
    exact pull_equation h hy' hn' hr' hf'
  exact ⟨T,sub.trans hu,ho,hc,hx',n,hle,c,hd,_,hh.witness ch' hd hx'
    (pull_regular h hx hf.self_of_nhds hd hi)⟩


end Connection
end Field
end Spectral
end Heat.Flows
