module

public import Heat.Flows.AnalyticRing

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

variable {U : Region} {f g : Scalar} {x : Point}

lemma direction_coord (h : AnalyticAt ℝ f x) (i : Fin 3) :
    dir i f x = coordinate i f x := (dir_post h (ContinuousLinearMap.id ℝ ℝ) i).symm

lemma trace_lap (h : AnalyticAt ℝ f x) :
    traceLap f x = laplacian f x := (trace_post h (ContinuousLinearMap.id ℝ ℝ)).symm

def derive (i : Fin 3) (v : RingOf U) : RingOf U :=
  restrict U (f := dir i (ambient v)) (fun _ hx => ana_dir (analytic v _ hx) i)

lemma derive_apply (i : Fin 3) (v : RingOf U) (x : U.space) :
    (derive i v).val x = coordinate i (ambient v) x :=
  direction_coord (analytic v _ x.property) i

lemma derive_add (i : Fin 3) (v w : RingOf U) : derive i (v+w) = derive i v + derive i w := by
  apply Subtype.ext
  funext x
  have he : ambient (v + w) = ambient v + ambient w := map_add (extend U.space) _ _
  change dir i (ambient (v+w)) x = dir i (ambient v) x + dir i (ambient w) x
  rw [he,dir_add (analytic v _ x.property) (analytic w _ x.property)]

lemma derive_product (i : Fin 3) (v w : RingOf U) :
    derive i (v*w) = v * derive i w + w * derive i v := by
  apply Subtype.ext
  funext x
  change (derive i (v*w)).val x = v.val x * (derive i w).val x + w.val x * (derive i v).val x
  have he : ambient (v * w) =ᶠ[𝓝 (x : Point)] fun y => ambient v y * ambient w y := by
    filter_upwards [U.dom.eventually_mem x.property] with y hy
    rw [at_mem _ hy,at_mem _ hy,at_mem _ hy]
    rfl
  rw [derive_apply,derive_apply,derive_apply,coord_congr he,
    partial_product (analytic v _ x.property).differentiableAt
      (analytic w _ x.property).differentiableAt,
    at_mem v x.property,at_mem w x.property]
  ring

def partialD (U : Region) (i : Fin 3) : Derivation ℤ (RingOf U) (RingOf U) :=
  let f : RingOf U →+ RingOf U := {
    toFun := derive i
    map_add' := derive_add i
    map_zero' := by simpa using derive_product i (0 : RingOf U) 0 }
  Derivation.mk' f.toIntLinearMap (fun a b => derive_product i a b)

theorem partialD_restrict (hf : AnalyticOnNhd ℝ f U.space) (i : Fin 3) :
    partialD U i (restrict U hf) =
      restrict U (f := dir i f) (fun _ hx => ana_dir (hf _ hx) i) := by
  apply Subtype.ext
  funext x
  exact (derive_apply i (restrict U hf) x).trans
    ((coord_congr (ambient_germ hf x.property) i).trans (direction_coord (hf _ x.property) i).symm)


section

variable (U : Region) (K : Type) [Field K] [Algebra (RingOf U) K] [IsFractionRing (RingOf U) K]

def D (i : Fin 3) : Derivation ℤ K K :=
  QuotientRule.extend (partialD U i) K

lemma D_embed (i : Fin 3) (v : RingOf U) :
    D U K i (embed U K v) = embed U K (partialD U i v) :=
  QuotientRule.extend_map (K := K) (partialD U i) v

end

end SpatialField
end Heat.Flows
