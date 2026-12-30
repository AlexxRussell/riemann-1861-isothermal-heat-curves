module

public import Heat.Flows.TransOrthogonal
public import Heat.Flows.SharpInfinite
public import Heat.Weighted.Calculus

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


open Heat.Weighted Fields
variable {κ : ℝ}

lemma square_grad (ha : AnalyticAt ℝ a x) :
    gradient (fun z => a z ^ 2) x = (2 * a x) • gradient a x := by
  funext i
  exact coord_square ha.contDiffAt i

lemma ladder (h : LineChart B a b A vertical W 0)
    (hg : ∀ x ∈ B, gradient a x ⬝ᵥ gradient a x = 1)
    (hl : ∀ x ∈ B, a x * laplacian a x = κ) (hk : 0 ≤ κ) :
    EqualMetric.Ladder B a b (fun y => a y ^ 2) 4 (2*κ+2) := by
  refine ⟨h.dom,⟨fun _ hy => (h.first _ hy).pow _,
    fun _ _ _ _ he => congrArg (· ^ 2) (pair_eq_iff.mp he).1⟩,?_,?_,by norm_num,by positivity⟩
  · intro y hy
    rw [square_grad (h.first _ hy),smul_dotProduct,dotProduct_smul,hg _ hy,smul_eq_mul,smul_eq_mul]
    ring
  intro y hy
  rw [lap_square (h.first _ hy).contDiffAt,hg _ hy,← hl _ hy]
  ring

/-- Powers of the squared distance yield nilpotent chains of unbounded
length for all three Euclidean radial operators. -/
theorem infinite (h : LineChart B a b A vertical W 0)
    (hg : ∀ x ∈ B, gradient a x ⬝ᵥ gradient a x = 1)
    (hl : ∀ x ∈ B, a x * laplacian a x = κ) (hk : 0 ≤ κ)
    (hb : B.Nonempty) (hi : IsOpen I) (ht : I.Nonempty) (he : Six.Pencil.Fits B a b E) :
    ¬ FiniteDimensional ℝ (space h.dom hi E) := by
  obtain ⟨x,hx,hn⟩ : ∃ x ∈ B, a x ≠ 0 := by
    by_contra! hc
    obtain ⟨y,hy⟩ := hb
    have hh : a =ᶠ[𝓝 y] fun _ => 0 := (h.dom.eventually_mem hy).mono hc
    have hz : gradient (fun _ => 0) y = 0 := by funext i; simp [gradient,coordinate]
    have ht := hg y hy
    rw [grad_congr hh,hz,zero_dotProduct] at ht
    exact zero_ne_one ht
  apply Sharp.infinite_of_trace (d := gradient a x) h.dom hi hx he
  apply (ladder h hg hl hk).infinite hi ht hx
  rw [square_grad (h.first _ hx),smul_dotProduct,hg _ hx,smul_eq_mul,mul_one]
  exact mul_ne_zero two_ne_zero hn

end Transnormal
end Heat.Flows
