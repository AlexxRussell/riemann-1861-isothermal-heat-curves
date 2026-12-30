module

public import Heat.Flows.PolarHeight
public import Heat.Flows.Quadratic
public import Heat.Flows.ChangingDimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Polar
open Heat.Weighted
open scoped ContDiff

variable {B : Set Point} {p c : Point} {θ : Scalar} {k ρ : ℝ}

namespace Branch
open Changing Quadratic
variable (h : Branch B θ) (hk : 0 < k) (hp : p ∈ B)

include h hk hp

lemma orthogonal : gradient θ p ⬝ᵥ gradient (height k) p = 0 := by
  have hr := h.away _ hp
  have e := congrArg (fun v => gradient θ p ⬝ᵥ v) (height_grad hk hr)
  have hz : gradient θ p ⬝ᵥ ![0,0,1] = 0 := by simp [h.grad hp]
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm (gradient θ p)
    (gradient r p),h.perpendicular hp,hz,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left hr.ne'

lemma independent : regular θ (height k) p := by
  have hr := h.away _ hp
  have hn : gradient θ p ≠ 0 := by
    intro e
    have hh := h.norm hp
    rw [e,zero_dotProduct] at hh
    exact (by positivity : 0 < 1/(r p)^2).ne hh
  intro hc
  obtain ⟨a,ha⟩ := Heat.Helmholtz.parallel hc hn
  have he := height_radial hk hr
  rw [ha,dotProduct_smul,h.perpendicular hp,smul_zero] at he
  exact (div_neg_of_neg_of_pos (neg_neg_of_pos (height_pos hk hr)) hr).ne he.symm

lemma gram_eq : gram θ (height k) p = base (k^2) (pair θ (height k) p) +
    (1/(r p)^2) • symbol (pair θ (height k) p) := by
  rw [gram,h.norm hp,h.orthogonal hk hp,height_norm hk (h.away p hp)]
  funext i
  fin_cases i <;> simp [base,symbol,pair]

lemma drift_eq : drift θ (height k) p = flow (k^2) (pair θ (height k) p) +
    (1/(r p)^2) • flow 1 (pair θ (height k) p) := by
  funext i
  fin_cases i <;> simp [drift,pair,h.harmonic hp,height_lap hk (h.away p hp),flow]


omit hk in
lemma same_radius {y : Point} (hy : y ∈ B) (he : gram θ (height k) y = gram θ (height k) p) :
    r y = r p := by
  have hh := congrFun he 0
  change gradient θ y ⬝ᵥ gradient θ y = gradient θ p ⬝ᵥ gradient θ p at hh
  rw [h.norm hy,h.norm hp,one_div,one_div,_root_.inv_inj] at hh
  exact (sq_eq_sq₀ (h.away y hy).le (h.away p hp).le).mp hh

lemma same_third {y : Point} (hy : y ∈ B) (hg : gram θ (height k) y = gram θ (height k) p)
    (he : height k y = height k p) : y 2 ^ 2 = p 2 ^ 2 := by
  unfold height at he
  rw [h.same_radius hp hy hg] at he
  have hh := (div_left_inj₀ (mul_pos hk (h.away p hp)).ne').mp he
  have ha := le_antisymm (cosh_le_cosh.mp hh.le) (cosh_le_cosh.mp hh.ge)
  rw [abs_mul,abs_mul,abs_of_pos hk,mul_right_inj' hk.ne'] at ha
  rw [← sq_abs (y 2),← sq_abs (p 2),ha]

lemma line {y : Point} (hy : y ∈ B) (hq : θ y = θ p ∧ height k y = height k p) :
    gram θ (height k) y - gram θ (height k) p =
      (1/(r y)^2 - 1/(r p)^2) • symbol (pair θ (height k) p) := by
  rw [h.gram_eq hk hy,h.gram_eq hk hp,pair_eq_iff.mpr hq,sub_smul]
  abel

lemma ranks : TwoRanks θ (height k) B p := by
  have hd : symbol (pair θ (height k) p) ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he 0 : (1:ℝ) = 0)
  refine rank_two_by_rigidity h.dom hp (h.ana _ hp).contDiffAt
    (height_analytic hk (h.away _ hp)).contDiffAt (h.independent hk hp) hd
    (fun _ hq => ⟨_,h.line hk hp hq.1 hq.2⟩) ?_
  intro s hs hconn hm hg y hy
  have ht := h.same_radius hp (hs hy).1 (hg y hy)
  have hθ := (hs hy).2.1
  refine three_coords ?_ ?_ (square_constant hconn (continuous_apply 2) hm
    (fun z hz => h.same_third hk hp (hs hz).1 (hg z hz) (hs hz).2.2) hy)
  · rw [← h.x y (hs hy).1,ht,hθ,h.x p hp]
  · rw [← h.y y (hs hy).1,ht,hθ,h.y p hp]

omit hp in
theorem chart : Data B θ (height k) (k^2) where
  dom := h.dom
  first := h.ana
  second := fun p hp => height_analytic hk (h.away p hp)
  reg := fun p hp => h.independent hk hp
  image := fun p hp => ⟨_,h.gram_eq hk hp,h.drift_eq hk hp⟩
  varies := by
    intro U hu ho p hp
    have hh : Branch U θ := ⟨ho,fun _ hy => h.away _ (hu hy),fun _ hy => h.ana _ (hu hy),
      fun _ hy => h.x _ (hu hy),fun _ hy => h.y _ (hu hy)⟩
    exact (hh.ranks hk hp).1

end Branch
end Polar
end Heat.Flows
