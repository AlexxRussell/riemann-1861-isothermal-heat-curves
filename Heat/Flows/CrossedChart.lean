module

public import Heat.Flows.CrossedMetric

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

variable {D : Set Point}


namespace Frame
variable (h : Frame B D θ) (hx : x ∈ B)

include h hx

lemma recover {y : Point} (hy : y ∈ B) (hf : r y = r x ∧ (θ ∘ reflect) y = (θ ∘ reflect) x)
    (hg : gram r (θ ∘ reflect) y = gram r (θ ∘ reflect) x) :
    y 0 ^ 2 = x 0 ^ 2 ∧ y 1 = x 1 ∧ y 2 = x 2 := by
  have e := congrFun hg 2
  change gradient (θ ∘ reflect) y ⬝ᵥ gradient (θ ∘ reflect) y =
    gradient (θ ∘ reflect) x ⬝ᵥ gradient (θ ∘ reflect) x at e
  rw [h.norm hy,h.norm hx,one_div,one_div,_root_.inv_inj] at e
  have ez := (sq_eq_sq₀ (h.angle.away _ (h.maps hy)).le (h.angle.away _ (h.maps hx)).le).mp e
  have ht : θ (reflect y) = θ (reflect x) := hf.2
  have ey : y 1 = x 1 := by
    change reflect y 1 = reflect x 1
    rw [← h.angle.y _ (h.maps hy),ez,ht,h.angle.y _ (h.maps hx)]
  refine ⟨?_,ey,?_⟩
  · have eq := r_sq y
    rw [hf.1,ey,r_sq] at eq
    exact (add_right_cancel eq).symm
  change reflect y 0 = reflect x 0
  rw [← h.angle.x _ (h.maps hy),ez,ht,h.angle.x _ (h.maps hx)]

theorem ranks : TwoRanks r (θ ∘ reflect) B x := by
  have hd : Split.last ≠ 0 := by
    intro e
    exact one_ne_zero (congrFun e 2 : (1:ℝ) = 0)
  refine rank_two_by_rigidity h.dom hx (Polar.radial_analytic (h.away _ hx)).contDiffAt
    (h.smooth hx).contDiffAt (h.independent hx) hd ?_ ?_
  · intro y hy
    refine ⟨1 / (r (reflect y))^2 - 1 / (r (reflect x))^2,?_⟩
    rw [h.gram_eq hy.1,h.gram_eq hx,pair_eq_iff.mpr hy.2,sub_smul,vertical]
    abel
  intro s hs hconn hm hg y hy
  have hh (z) (hz : z ∈ s) := h.recover hx (hs hz).1 (hs hz).2 (hg z hz)
  exact three_coords (square_constant hconn (continuous_apply 0) hm
    (fun z hz => (hh z hz).1) hy) (hh y hy).2.1 (hh y hy).2.2

omit hx in
theorem chart : Chart B r (θ ∘ reflect) where
  dom := h.dom
  first := fun x hx => Polar.radial_analytic (h.away _ hx)
  second := fun x hx => h.smooth hx
  reg := fun x hx => h.independent hx
  image := by
    intro y hy
    exact ⟨_,h.gram_eq hy,by rw [h.drift_eq hy,Pi.zero_apply,smul_zero,add_zero]⟩
  varies := by
    intro U hu ho y hy
    have hh : Frame U D θ := ⟨ho,fun _ hz => h.away _ (hu hz),fun _ hz => h.maps (hu hz),h.angle⟩
    exact (hh.ranks hy).1

end Frame

end Crossed
end Transnormal
end Heat.Flows
