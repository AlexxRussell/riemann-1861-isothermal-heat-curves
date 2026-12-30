module

public import Heat.Helmholtz.NullClassify

@[expose] public section

/-! Invariance of the Helmholtz conditions and generic rank under independent mode rescalings. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b c f g l : Scalar} {B : Set Point} {μ ν ρ α β γ d r s : ℝ}
    {h : ℂ → ℂ}

structure Scaling (B : Set Point) (a b : Scalar) (d : ℝ) : Prop where
  nonzero : d ≠ 0
  value : ∀ x ∈ B, b x = d*a x

lemma Scaling.transfer (h : Scaling B a f r) (ho : IsOpen B)
    (ha : EigenOn B a μ) : EigenOn B f μ := by
  have hd : ContDiffOn ℝ 2 (fun y => r*a y) B := contDiffOn_const.mul ha.1
  refine ⟨hd.congr h.value,?_⟩
  intro x hx
  have hn : f =ᶠ[𝓝 x] fun y => r*a y + 0*a y + 0 := by
    filter_upwards [ho.eventually_mem hx] with y hy
    simp [h.value y hy]
  have h₀ := ha.1.contDiffAt (ho.mem_nhds hx)
  rw [lap_congr hn,lap_affine h₀ h₀,ha.2 x hx,h.value x hx]
  ring

lemma Scaling.grad (h : Scaling B a f r) (ho : IsOpen B) (ha : EigenOn B a μ)
    (hx : x ∈ B) : gradient f x = r • gradient a x := by
  have hn : f =ᶠ[𝓝 x] fun y => r*a y := (ho.eventually_mem hx).mono h.value
  rw [grad_congr hn,grad_scaled (Reg.eigen_analytic ho ha _ hx).differentiableAt]

lemma Scaling.regular (h : Scaling B a f r) (k : Scaling B b g s) (ho : IsOpen B)
    (ha : EigenOn B a μ) (hb : EigenOn B b ν)
    (hx : x ∈ B) (hr : regular a b x) : regular f g x := by
  unfold Flows.regular
  rw [h.grad ho ha hx,k.grad ho hb hx,map_smul,map_smul,LinearMap.smul_apply]
  exact smul_ne_zero k.nonzero (smul_ne_zero h.nonzero hr)

lemma Scaling.active (h : Scaling B a f r) (k : Scaling B b g s) (ho : IsOpen B)
    (ha : EigenOn B a μ) (hb : EigenOn B b ν)
    (hr : Active B a b) : Active B f g := by
  obtain ⟨x,hx,hx'⟩ := hr
  exact ⟨x,hx,h.regular k ho ha hb hx hx'⟩

lemma Scaling.arc (h : Scaling B a f r) (k : Scaling B b g s) (ho : IsOpen B)
    (ha : EigenOn B a μ) (hb : EigenOn B b ν) (hx : x ∈ B) :
    arcRank f g B x = arcRank a b B x := by
  have hd : r*s-0*0 ≠ 0 := by simpa using mul_ne_zero h.nonzero k.nonzero
  have he : fibre f g B x = fibre a b B x := by
    ext y
    by_cases hy : y ∈ B
    · simp [fibre,hy,h.value y hy,k.value y hy,h.value x hx,k.value x hx,h.nonzero,k.nonzero]
    simp [fibre,hy]
  have h₁ (y : Point) (hy : y ∈ fibre a b B x) :
      gradient f y = r • gradient a y + (0:ℝ) • gradient b y := by
    rw [h.grad ho ha hy.1,zero_smul,add_zero]
  have h₂ (y : Point) (hy : y ∈ fibre a b B x) :
      gradient g y = (0:ℝ) • gradient a y + s • gradient b y := by
    rw [k.grad ho hb hy.1,zero_smul,zero_add]
  exact (change_ranks hd he h₁ h₂).1

lemma Scaling.triple (h : Scaling B a f r) (k : Scaling B b g s) (e : Scaling B c l d)
    (ho : IsOpen B) (ht : Triple B a b c μ ν ρ) (hr : ∀ x ∈ B, Flows.regular a b x) :
    Triple B f g l μ ν ρ := by
  refine ⟨ht.distinct,h.transfer ho ht.first,k.transfer ho ht.second,e.transfer ho ht.third,?_⟩
  intro x hx
  obtain ⟨v,w,he⟩ := coefficients (ht.rank _ hx) (hr _ hx)
  apply plane_of_regular (h.regular k ho ht.first ht.second hx (hr _ hx))
    (r := d*v/r) (s := d*w/s)
  rw [e.grad ho ht.third hx,h.grad ho ht.first hx,k.grad ho ht.second hx,he,smul_add,
    smul_smul,smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ h.nonzero,div_mul_cancel₀ _ k.nonzero]

lemma Form.scalings (he : Form B a b c α β d γ h) :
    Scaling B (firstMode α h) a 1 ∧ Scaling B (secondMode β h) b d ∧
    Scaling B (productMode α β h) c (γ*d) := by
  refine ⟨⟨one_ne_zero,fun x hx => by rw [he.first x hx,one_mul]⟩,
    ⟨he.scale,he.second⟩,mul_ne_zero he.factor he.scale,?_⟩
  intro x hx
  rw [he.third _ hx,he.first _ hx,he.second _ hx,productMode]
  ring

theorem Form.triple (he : Form B a b c α β d γ h) (ho : IsOpen B) :
    Triple B a b c (α^2) (β^2) ((α+β)^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := he.scalings
  exact h₁.triple h₂ h₃ ho (product_triple he.distinct he.analytic he.regular)
    fun x hx => mode_regular α β (he.analytic _ hx) (he.regular _ hx)

theorem Form.rank (he : Form B a b c α β d γ h) (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : B.Nonempty) : RankCase B a b c 3 := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨h₁,h₂,h₃⟩ := he.scalings
  have ht := product_triple he.distinct he.analytic he.regular
  obtain ⟨_,ha,hb,hc'⟩ := product_independent (α:=α) (β:=β) ho hx he.analytic he.regular
  have hi : IndependentPairs B a b c :=
    ⟨h₁.active h₂ ho ht.first ht.second ha,h₂.active h₃ ho ht.second ht.third hb,
      h₃.active h₁ ho ht.third ht.first hc'⟩
  have aux {a b : Scalar} (h : Active B a b) : ¬ Constant B a := by
    obtain ⟨y,hy,hy'⟩ := h
    exact regular_varies ho hy hy'
  have hv : Varying B a b c := ⟨aux hi.1,aux hi.2.1,aux hi.2.2⟩
  refine ⟨hv,hi,le_antisymm (nonconstant_bound (he.triple ho) ho hc hv) ?_⟩
  obtain ⟨z,hz,hh⟩ := three_somewhere ho hx he.distinct (he.analytic _ hx) (he.regular _ hx)
  rw [← h₁.arc h₂ ho ht.first ht.second hz] at hh
  exact hh.trans (rank_bound (he.triple ho) ho hz (h₁.regular h₂ ho ht.first ht.second hz
    (mode_regular α β (he.analytic _ hz) (he.regular _ hz))))

end Heat.Helmholtz.Null
