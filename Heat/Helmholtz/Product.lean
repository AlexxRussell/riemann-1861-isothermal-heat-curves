module

public import Heat.Helmholtz.InverseArc
public import Heat.Helmholtz.Inhabited

@[expose] public section

/-! Holomorphic product triples on arbitrary connected open sets.
Their generic rank is exactly three for every regular holomorphic germ. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


open Flows Matrix

variable {h : ℂ → ℂ} {B : Set Point} {p : Point} {α β : ℝ}

def Distinct (α β : ℝ) : Prop :=
  α^2 ≠ β^2 ∧ α^2 ≠ (α+β)^2 ∧ β^2 ≠ (α+β)^2

lemma Distinct.ne (hd : Distinct α β) :
    α ≠ 0 ∧ β ≠ 0 ∧ α+β ≠ 0 ∧ α ≠ β := by
  refine ⟨fun e => hd.2.2 (by rw [e,zero_add]),fun e => hd.2.1 (by rw [e,add_zero]),
    fun e => hd.1 ?_,fun e => hd.1 (by rw [e])⟩
  rw [show α = -β by linarith]
  ring

theorem three_somewhere (ho : IsOpen B) (hp : p ∈ B) (hd : Distinct α β)
    (ha : AnalyticAt ℂ h (proj p)) (hn : deriv h (proj p) ≠ 0) :
    ∃ x ∈ B, 3 ≤ arcRank (firstMode α h) (secondMode β h) B x := by
  obtain ⟨l,hl,hb⟩ := inverse_branch ha hn
  obtain ⟨hα,hβ,hs,hne⟩ := hd.ne
  by_contra! hr
  have hq : ContinuousAt (fun z => point (l z) (p 2)) (h (proj p)) :=
    point_cont hb.self_of_nhds.1.continuousAt continuousAt_const
  have hx : ∀ᶠ z in 𝓝 (h (proj p)), point (l z) (p 2) ∈ B :=
    hq.eventually (ho.eventually_mem (by simpa [hl]))
  apply no_two_wave hα hβ hs hne hb.self_of_nhds.1.deriv hb.self_of_nhds.nonzero
  filter_upwards [hx,eventually_eventually_nhds.mpr hb] with z hz hh
  exact mass_from_rank ho hz hne hh (Nat.le_of_lt_succ (hr _ hz))

def productMode (α β : ℝ) (h : ℂ → ℂ) (x : Point) :=
  firstMode α h x * secondMode β h x

lemma product_formula (α β : ℝ) (h : ℂ → ℂ) :
    productMode α β h = secondMode (α+β) (fun z => h z ^ 2 / 2) := by
  funext x
  simp [productMode,firstMode,secondMode,mode,add_mul,Real.exp_add,sq]
  ring

theorem product_triple (hd : Distinct α β) (ha : ∀ x ∈ B, AnalyticAt ℂ h (proj x))
    (hn : ∀ x ∈ B, deriv h (proj x) ≠ 0) :
    Triple B (firstMode α h) (secondMode β h) (productMode α β h)
      (α^2) (β^2) ((α+β)^2) := by
  refine ⟨hd,mode_eigen reCLM α ha,mode_eigen imCLM β ha,?_,?_⟩
  · rw [product_formula]
    apply mode_eigen
    intro x hx
    exact ((ha x hx).pow 2).div analyticAt_const (by norm_num)
  intro x hx
  exact plane_of_regular (mode_regular α β (ha x hx) (hn x hx))
    (product_gradient (mode_analytic reCLM α (ha x hx)).differentiableAt
      (mode_analytic imCLM β (ha x hx)).differentiableAt)

lemma varying_witness {a : Scalar} (ha : ¬ Constant B a) : ∃ x ∈ B, a x ≠ 0 := by
  by_contra! hz
  exact ha ⟨0,hz⟩

lemma product_independent (ho : IsOpen B) (hp : p ∈ B)
    (ha : ∀ x ∈ B, AnalyticAt ℂ h (proj x)) (hn : ∀ x ∈ B, deriv h (proj x) ≠ 0) :
    Varying B (firstMode α h) (secondMode β h) (productMode α β h) ∧
    IndependentPairs B (firstMode α h) (secondMode β h) (productMode α β h) := by
  have hr := fun x hx => mode_regular α β (ha x hx) (hn x hx)
  have hv := regular_varies ho hp (hr p hp)
  have hv' := regular_varies ho hp (regular_swap (hr p hp))
  have hg (x : Point) (hx : x ∈ B) : gradient (productMode α β h) x =
      secondMode β h x • gradient (firstMode α h) x +
      firstMode α h x • gradient (secondMode β h) x :=
    product_gradient (mode_analytic reCLM α (ha x hx)).differentiableAt
      (mode_analytic imCLM β (ha x hx)).differentiableAt
  obtain ⟨x,hx,ex⟩ := varying_witness hv
  obtain ⟨y,hy,ey⟩ := varying_witness hv'
  have e₁ : regular (secondMode β h) (productMode α β h) y := by
    unfold regular
    rw [hg y hy,map_add,map_smul,map_smul,cross_self,smul_zero,add_zero]
    exact smul_ne_zero ey (regular_swap (hr y hy))
  have e₂ : regular (productMode α β h) (firstMode α h) x := by
    apply regular_swap
    unfold regular
    rw [hg x hx,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add]
    exact smul_ne_zero ex (hr x hx)
  exact ⟨⟨hv,hv',regular_varies ho hx e₂⟩,⟨p,hp,hr p hp⟩,⟨y,hy,e₁⟩,⟨x,hx,e₂⟩⟩

theorem product_class (ho : IsOpen B) (hc : IsPreconnected B) (hb : B.Nonempty)
    (hd : Distinct α β) (ha : ∀ x ∈ B, AnalyticAt ℂ h (proj x))
    (hn : ∀ x ∈ B, deriv h (proj x) ≠ 0) :
    Belongs B (firstMode α h) (secondMode β h) (productMode α β h) .three := by
  obtain ⟨p,hp⟩ := hb
  have ht := product_triple hd ha hn
  obtain ⟨hv,hi⟩ := product_independent (α:=α) (β:=β) ho hp ha hn
  refine ⟨hv,hi,le_antisymm (nonconstant_bound ht ho hc hv) ?_⟩
  obtain ⟨x,hx,hh⟩ := three_somewhere ho hp hd (ha p hp) (hn p hp)
  exact hh.trans (rank_bound ht ho hx (mode_regular α β (ha x hx) (hn x hx)))

end Heat.Helmholtz.Hol
