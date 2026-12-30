module

public import Heat.Flows.Calculus

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! A continuous scalar function on a connected set satisfying a
nontrivial quartic equation is constant. This will be used to exclude
constant-Gram arcs without choosing a particular fibre parametrization. -/

lemma deriv_zero_near {f g : ℝ → ℝ} {t : ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (h : ∀ᶠ x in 𝓝 t, f x = 0) : ∀ᶠ x in 𝓝 t, g x = 0 := by
  filter_upwards [eventually_eventually_nhds.mpr h] with x hx
  exact (hd x).unique ((hasDerivAt_const x 0).congr_of_eventuallyEq hx)

lemma quartic_leading {a b c d e t : ℝ}
    (h : ∀ᶠ x in 𝓝 t, a*x^4 + b*x^3 + c*x^2 + d*x + e = 0) : a = 0 := by
  have h₁ := deriv_zero_near (g := fun x => 4*a*x^3 + 3*b*x^2 + 2*c*x + d)
    (fun _ => by compute_derivative) h
  have h₂ := deriv_zero_near (g := fun x => 12*a*x^2 + 6*b*x + 2*c)
    (fun _ => by compute_derivative) h₁
  have h₃ := deriv_zero_near (g := fun x => 24*a*x + 6*b) (fun _ => by compute_derivative) h₂
  have h₄ := deriv_zero_near (g := fun _ => 24*a) (fun _ => by compute_derivative) h₃
  linarith only [h₄.self_of_nhds]

variable {s : Set Point} {f : Scalar} {p x : Point}

theorem quartic_constant (hs : IsPreconnected s) (hf : Continuous f)
    {a b c d e : ℝ} (ha : a ≠ 0)
    (h : ∀ x ∈ s, a*f x^4 + b*f x^3 + c*f x^2 + d*f x + e = 0)
    (hp : p ∈ s) (hx : x ∈ s) : f x = f p := by
  have hle (x) (hx : x ∈ s) (y) (hy : y ∈ s) : ¬f x < f y := by
    intro hxy
    obtain ⟨t,ht,ht'⟩ := exists_between hxy
    apply ha
    apply quartic_leading (b := b) (c := c) (d := d) (e := e) (t := t)
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (f x) (f y) from ⟨ht,ht'⟩)] with z hz
    obtain ⟨w,hw,rfl⟩ := hs.intermediate_value hx hy hf.continuousOn (Ioo_subset_Icc_self hz)
    exact h _ hw
  exact le_antisymm (not_lt.mp (hle _ hp _ hx)) (not_lt.mp (hle _ hx _ hp))

theorem square_constant (hs : IsPreconnected s) (hf : Continuous f) (hp : p ∈ s)
    (h : ∀ x ∈ s, f x ^ 2 = f p ^ 2) (hx : x ∈ s) : f x = f p := by
  apply quartic_constant hs hf (a := 1) (b := 0) (c := 0) (d := 0) (e := -(f p)^4)
    one_ne_zero _ hp hx
  intro y hy
  linear_combination (f y ^ 2 + f p ^ 2) * h y hy

/-- A quadratic identity between the product of two quadratics and a square
can hold on a nonconstant connected image only if the leading terms match. -/
theorem product_constant (hs : IsPreconnected s) (hf : Continuous f)
    {a b c d e g k l m : ℝ} (ha : a*d ≠ k^2)
    (h : ∀ x ∈ s, (a*f x^2 + b*f x + c) * (d*f x^2 + e*f x + g) =
      (k*f x^2 + l*f x + m)^2)
    (hp : p ∈ s) (hx : x ∈ s) : f x = f p := by
  apply quartic_constant hs hf (sub_ne_zero.mpr ha)
    (b := a*e + b*d - 2*k*l) (c := a*g + b*e + c*d - 2*k*m - l^2)
    (d := b*g + c*e - 2*l*m) (e := c*g - m^2) _ hp hx
  intro y hy
  linear_combination h y hy


end Heat.Flows
