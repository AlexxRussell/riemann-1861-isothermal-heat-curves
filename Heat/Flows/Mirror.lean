module

public import Heat.Flows.Descent
public import Heat.Flows.Isotropic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Two overlapping sheets of a one-dimensional heat equation.
Whenever the change of coordinates between them has slope different
from ±1, identical analytic heat data on the two sheets must be constant.

The proof uses the difference of the two squared spatial derivatives.
It is constant near the overlap, so the admissible spatial data modulo
constants have dimension at most one. The heat equation then gives a
second conserved energy, on the full interval. -/

namespace Mirror

variable {J I : Set ℝ} {σ f g : ℝ → ℝ} {q : ℝ}

structure Overlap (J : Set ℝ) (σ : ℝ → ℝ) (q : ℝ) : Prop where
  source : 0 ∈ J
  target : q ∈ J
  value : σ 0 = q
  smooth : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ σ x
  slope : ∀ᶠ x in 𝓝 0, deriv σ x ^ 2 ≠ 1

structure Matched (J : Set ℝ) (σ f : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ f J
  value : ∀ᶠ x in 𝓝 0, f (σ x) = f x
  second : ∀ᶠ x in 𝓝 0, deriv (deriv f) (σ x) = deriv (deriv f) x

lemma Matched.first (h : Matched J σ f) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt f (deriv f x) x := (h.analytic x hx).differentiableAt.hasDerivAt

lemma Matched.next (h : Matched J σ f) {x : ℝ} (hx : x ∈ J) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  (h.analytic x hx).deriv.differentiableAt.hasDerivAt

lemma Overlap.near (h : Overlap J σ q) (ho : IsOpen J) : ∀ᶠ x in 𝓝 0, σ x ∈ J :=
  h.smooth.self_of_nhds.continuousAt (ho.mem_nhds (by rw [h.value]; exact h.target))

lemma Matched.sub_mul (hf : Matched J σ f) (hg : Matched J σ g) (c : ℝ)
    (ho : IsOpen J) (hs : Overlap J σ q) : Matched J σ (fun x => f x - c * g x) := by
  have h₁ (x) (hx : x ∈ J) : deriv (fun y => f y - c*g y) x = deriv f x - c*deriv g x :=
    ((hf.first hx).fun_sub ((hg.first hx).const_mul c)).deriv
  have h₂ (x) (hx : x ∈ J) : deriv (deriv (fun y => f y - c*g y)) x =
      deriv (deriv f) x - c*deriv (deriv g) x := by
    have h : deriv (fun y => f y - c*g y) =ᶠ[𝓝 x] (fun y => deriv f y - c*deriv g y) := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact h₁ _ hy
    exact h.deriv_eq.trans ((hf.next hx).fun_sub ((hg.next hx).const_mul c)).deriv
  refine ⟨fun x hx => (hf.analytic x hx).sub (analyticAt_const.mul (hg.analytic x hx)),?_,?_⟩
  · filter_upwards [hf.value,hg.value] with x hx hy
    rw [hx,hy]
  filter_upwards [ho.mem_nhds hs.source,hs.near ho,hf.second,hg.second] with x hx hy he he'
  rw [h₂ _ hy,h₂ _ hx,he,he']

lemma first_change (ho : IsOpen J) (hs : Overlap J σ q) (hf : Matched J σ f) :
    ∀ᶠ x in 𝓝 0, deriv f x = deriv f (σ x) * deriv σ x := by
  filter_upwards [ho.mem_nhds hs.source,hs.near ho,hs.smooth,
    eventually_eventually_nhds.mpr hf.value] with x hx hy hd he
  have h : HasDerivAt (f ∘ σ) (deriv f (σ x) * deriv σ x) x :=
    (hf.first hy).comp x hd.hasDerivAt
  exact (hf.first hx).unique (h.congr_of_eventuallyEq
    (show f ∘ σ =ᶠ[𝓝 x] f from he).symm)

lemma energy (ho : IsOpen J) (hs : Overlap J σ q) (hf : Matched J σ f) :
    ∀ᶠ x in 𝓝 0, deriv f x ^ 2 - deriv f (σ x) ^ 2 =
      deriv f 0 ^ 2 - deriv f q ^ 2 := by
  let e := fun x => deriv f x ^ 2 - deriv f (σ x) ^ 2
  have hd : ∀ᶠ x in 𝓝 0, HasDerivAt e 0 x := by
    filter_upwards [ho.mem_nhds hs.source, hs.near ho, hs.smooth,first_change ho hs hf,
      hf.second] with x hx hy hd h₁ h₂
    have hc := (hf.next hy).comp x hd.hasDerivAt
    apply ((hf.next hx).fun_pow 2 |>.fun_sub (hc.fun_pow 2)).congr_deriv
    simp only [Function.comp_apply,h₁,h₂]
    norm_num
    ring
  obtain ⟨l,r,hlr,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hd
  filter_upwards [isOpen_Ioo.mem_nhds hlr] with x hx
  have h' := constant_on_interval isOpen_Ioo isPreconnected_Ioo
    (f := e) (fun _ ht => h ht) _ hx _ hlr
  simpa only [e,hs.value] using h'


theorem constant_of_slope (ho : IsOpen J) (hc : IsPreconnected J)
    (hs : Overlap J σ q) (hf : Matched J σ f) (hz : deriv f q = 0) :
    ∀ x ∈ J, f x = f 0 := by
  have h₀ := (first_change ho hs hf).self_of_nhds
  rw [hs.value,hz,zero_mul] at h₀
  have h : ∀ᶠ x in 𝓝 0, HasDerivAt f 0 x := by
    filter_upwards [ho.mem_nhds hs.source,energy ho hs hf,first_change ho hs hf,hs.slope]
      with x hx he hd hn
    have hh : deriv f (σ x) ^ 2 * (deriv σ x^2 - 1) = 0 := by
      rw [h₀,hz,hd] at he
      linear_combination he
    have h' := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hn))
    apply (hf.first hx).congr_deriv
    rw [hd,h',zero_mul]
  obtain ⟨l,r,hlr,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have he : f =ᶠ[𝓝 0] (fun _ => f 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds hlr] with x hx
    exact constant_on_interval isOpen_Ioo isPreconnected_Ioo (fun _ ht => hh ht) _ hx _ hlr
  exact fun _ hx => hf.analytic.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc hs.source he hx

lemma affine_data (ho : IsOpen J) (hc : IsPreconnected J) (hs : Overlap J σ q)
    (hf : Matched J σ f) (hg : Matched J σ g) (hn : deriv f q ≠ 0) :
    ∃ c d, ∀ x ∈ J, g x = c*f x + d := by
  let c := deriv g q / deriv f q
  have hh : deriv (fun x => g x - c*f x) q = 0 := by
    rw [((hg.first hs.target).fun_sub ((hf.first hs.target).const_mul c)).deriv]
    unfold c
    rw [div_mul_cancel₀ _ hn, sub_self]
  have he := constant_of_slope ho hc hs (hg.sub_mul hf c ho hs) hh
  exact ⟨c,g 0-c*f 0,fun x hx => by linarith [he x hx]⟩

lemma conserved (ho : IsOpen J) (hc : IsPreconnected J) (hs : Overlap J σ q)
    (hf : Matched J σ f) {a b : ℝ}
    (h : ∀ x ∈ J, deriv (deriv f) x = a*f x + b) : deriv f q = 0 := by
  let e (x : ℝ) := deriv f x ^ 2 - a*f x^2 - 2*b*f x
  have hd (x) (hx : x ∈ J) : HasDerivAt e 0 x := by
    have h₀ := hf.first hx
    have h₁ := hf.next hx
    apply (((h₁.fun_pow 2).fun_sub ((h₀.fun_pow 2).const_mul a)).fun_sub
      (h₀.const_mul (2*b))).congr_deriv
    rw [h x hx]
    norm_num
    ring
  have he := constant_on_interval ho hc hd 0 hs.source q hs.target
  have hv : f q = f 0 := by simpa only [hs.value] using hf.value.self_of_nhds
  have h₀ := (first_change ho hs hf).self_of_nhds
  rw [hs.value] at h₀
  unfold e at he
  rw [h₀,hv] at he
  have hh : deriv f q ^ 2 * (deriv σ 0 ^ 2 - 1) = 0 := by linear_combination he
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_right
    (sub_ne_zero.mpr hs.slope.self_of_nhds))


/-- The separation step uses values at two points, so no interchange
of spatial and temporal derivatives is needed. -/
lemma separation {u : ℝ → ℝ → ℝ}
    (ho : IsOpen J) (hc : IsPreconnected J) (hi : IsOpen I) (hs : Overlap J σ q)
    (ha : ∀ t ∈ I, Matched J σ (u t))
    (hd : ∀ t ∈ I, ∀ x ∈ J, HasDerivAt (fun s => u s x) (deriv (deriv (u t)) x) t)
    {t : ℝ} (ht : t ∈ I) (hn : deriv (u t) q ≠ 0) :
    ∃ a b : ℝ, ∀ x ∈ J, deriv (deriv (u t)) x = a * u t x + b := by
  have hv : ∃ y ∈ J, u t y ≠ u t 0 := by
    by_contra! he
    apply hn
    have h : u t =ᶠ[𝓝 q] (fun _ => u t 0) := by
      filter_upwards [ho.mem_nhds hs.target] with y hy
      exact he _ hy
    rw [h.deriv_eq,deriv_const]
  obtain ⟨y,hy,hne⟩ := hv
  let f := u t
  let g := deriv (deriv f)
  let A := (g y - g 0) / (f y - f 0)
  refine ⟨A,g 0 - A*f 0,fun x hx => ?_⟩
  have he : (fun s => (u s x-u s 0)*(f y-f 0)) =ᶠ[𝓝 t]
      (fun s => (u s y-u s 0)*(f x-f 0)) := by
    filter_upwards [hi.mem_nhds ht] with s hs'
    obtain ⟨c,d,h⟩ := affine_data ho hc hs (ha t ht) (ha s hs') hn
    rw [h x hx,h y hy,h 0 hs.source]
    unfold f
    ring
  have hx' := ((hd t ht x hx).fun_sub (hd t ht 0 hs.source)).mul_const (f y-f 0)
  have hy' := ((hd t ht y hy).fun_sub (hd t ht 0 hs.source)).mul_const (f x-f 0)
  have he' : (g x - g 0)*(f y-f 0) = (g y-g 0)*(f x-f 0) :=
    hx'.unique (hy'.congr_of_eventuallyEq he)
  change g x = A*f x + (g 0 - A*f 0)
  have hn' : f y - f 0 ≠ 0 := sub_ne_zero.mpr hne
  unfold A
  field_simp
  linear_combination he'

theorem rigidity {u : ℝ → ℝ → ℝ}
    (ho : IsOpen J) (hc : IsPreconnected J) (hi : IsOpen I) (hs : Overlap J σ q)
    (ha : ∀ t ∈ I, AnalyticOnNhd ℝ (u t) J)
    (hd : ∀ t ∈ I, ∀ x ∈ J, HasDerivAt (fun s => u s x) (deriv (deriv (u t)) x) t)
    (he : ∀ᶠ x in 𝓝 0, ∀ t ∈ I, u t (σ x) = u t x) :
    ∀ t ∈ I, ∀ x ∈ J, u t x = u t 0 := by
  have hm (t) (ht : t ∈ I) : Matched J σ (u t) := by
    refine ⟨ha t ht,he.mono fun _ h => h t ht,?_⟩
    filter_upwards [ho.mem_nhds hs.source,hs.near ho,he] with x hx hy h
    have h' : (fun s => u s (σ x)) =ᶠ[𝓝 t] fun s => u s x := by
      filter_upwards [hi.mem_nhds ht] with s hs'
      exact h _ hs'
    exact (hd t ht _ hy).unique ((hd t ht _ hx).congr_of_eventuallyEq h')
  intro t ht
  apply constant_of_slope ho hc hs (hm t ht)
  by_contra hn
  obtain ⟨_,_,h⟩ := separation ho hc hi hs hm hd ht hn
  exact hn (conserved ho hc hs (hm t ht) h)

end Mirror
end Heat.Flows
