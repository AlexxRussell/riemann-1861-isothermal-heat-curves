module

public import Heat.Flows.TrackRelations
public import Heat.Flows.ReducedEquations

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

def records (a b : Scalar) (x : Point) (u : Track (pair a b x)) (j : ℕ) (g : Scalar) :=
  gradient g x = firstAt u j • gradient a x + secondAt u j • gradient b x

variable (h : Patch B U E a b A H W V) (hx : x ∈ U) (ho : IsOpen B)
    (hn : ∀ᶠ q in 𝓝 (pair a b x), H q 2 ≠ 0)
    (hr : Regular (normalized H V) (evolution A W (normalized H V)) (pair a b x))

include h hx ho hn hr

lemma tracks (hg : FiniteHeat.stable B E g) :
    ∃ w : Track (pair a b x),
      Profile (normalized H V) (evolution A W (normalized H V)) w ∧
        records a b x w 0 g ∧ records a b x w 1 (laplacian g) := by
  let v : ℕ → core ho E := fun j => (generator ho E)^[j] ⟨view B g,(mem_core ho).mpr hg⟩
  have next (j) : v (j+1) = generator ho E (v j) := Function.iterate_succ_apply' _ _ _
  choose F hf he using fun j => h.factor hx (v j)
  let w : Track (pair a b x) := fun j => Bivariate.atPoint (hf j)
  have hg' : FiniteHeat.extend B (v 0) =ᶠ[𝓝 x] g :=
    (ho.eventually_mem (h.sub hx)).mono fun _ hy => extend_mem (view B g) hy
  have hg'' : FiniteHeat.extend B (v 1) =ᶠ[𝓝 x] laplacian g := by
    filter_upwards [ho.eventually_mem (h.sub hx),eventually_eventually_nhds.mpr hg'] with y hy hg₀
    rw [show v 1 = generator ho E (v 0) from next 0,extend_mem _ hy]
    exact lap_congr hg₀
  have read (j) {f : Scalar} (hh : FiniteHeat.extend B (v j) =ᶠ[𝓝 x] f) :
      records a b x w j f := by
    exact (grad_congr (hh.symm.trans (he j))).trans
      (grad_chain (h.law.first x hx).differentiableAt (h.law.second x hx).differentiableAt
        (hf j).differentiableAt)
  refine ⟨w,?_,read 0 hg',read 1 hg''⟩
  intro j
  have hh := he (j+1)
  rw [next] at hh
  exact h.equations hx (v j) (hf j) (he j) (hf (j+1)) hh hn hr.first hr.second

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
