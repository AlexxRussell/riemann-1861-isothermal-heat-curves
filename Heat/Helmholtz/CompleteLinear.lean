module

public import Heat.Helmholtz.SpectralSpan

@[expose] public section

/-! Affine independence of three nonconstant modes. Any new
nonconstant mode in their affine span has the third eigenvalue and
coincides up to scaling and a permitted harmonic shift. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {a b c d : Scalar} {x : Point} {B : Set Point} {μ ν ρ σ : ℝ}

lemma local_const (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (he : EigenOn B c ρ) {k : ℝ} (hh : ∀ᶠ y in 𝓝 x, c y = k) : Constant B c :=
  ⟨k,fun _ hy => (Reg.eigen_analytic ho he).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc hx hh hy⟩

lemma no_affine (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hr : regular a b x) (hn : ¬ Constant B c) (u v k : ℝ) :
    ¬ ∀ᶠ y in 𝓝 x, c y = u*a y + v*b y + k := by
  intro he
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hh : ∀ᶠ y in 𝓝 x, u*(μ-ρ)*a y+v*(ν-ρ)*b y+(-ρ*k) = 0 := by
    filter_upwards [ho.mem_nhds hx,eventually_eventually_nhds.mpr he] with y hy hy'
    have hl := lap_congr (b:=fun z => u*a z+v*b z+k) hy'
    rw [lap_affine (ha y hy).contDiffAt (hb y hy).contDiffAt,h.first.2 y hy,h.second.2 y hy,
      h.third.2 y hy,hy'.self_of_nhds] at hl
    linear_combination -hl
  obtain ⟨hu,hv,_⟩ := affine_independent (ha x hx).differentiableAt
    (hb x hx).differentiableAt hr hh
  have u₀ := (mul_eq_zero.mp hu).resolve_right (sub_ne_zero.mpr h.distinct.2.1)
  have v₀ := (mul_eq_zero.mp hv).resolve_right (sub_ne_zero.mpr h.distinct.2.2)
  exact hn (local_const ho hc hx h.third (k:=k) (by simpa [u₀,v₀] using he))

lemma independent (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hr : regular a b x) (hn : ¬ Constant B c) {u v k t : ℝ}
    (he : ∀ᶠ y in 𝓝 x, u*a y + v*b y + k + t*c y = 0) :
    u = 0 ∧ v = 0 ∧ k = 0 ∧ t = 0 := by
  have ht : t = 0 := by
    by_contra ht
    apply no_affine h ho hc hx hr hn (-u/t) (-v/t) (-k/t)
    filter_upwards [he] with y hy
    field_simp
    linear_combination hy
  have hh : ∀ᶠ y in 𝓝 x, u*a y + v*b y + k = 0 := by simpa [ht] using he
  obtain ⟨hu,hv,hk⟩ := affine_independent (Reg.eigen_analytic ho h.first x hx).differentiableAt
    (Reg.eigen_analytic ho h.second x hx).differentiableAt hr hh
  exact ⟨hu,hv,hk,ht⟩

def EquivalentModes (B : Set Point) (c d : Scalar) (ρ σ : ℝ) : Prop :=
  ρ = σ ∧ ∃ t k : ℝ, t ≠ 0 ∧ ρ*k = 0 ∧ ∀ x ∈ B, d x = t*c x+k

lemma supported_of_local (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hx : x ∈ B) (hr : regular a b x) (hn : ¬ Constant B c)
    (hd : EigenOn B d σ)
    {u v k t : ℝ} (he : ∀ᶠ y in 𝓝 x, d y = u*a y + v*b y + k + t*c y) :
    Supported B a b c d μ ν ρ σ := by
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have h₃ := Reg.eigen_analytic ho h.third
  let g := fun y => u*a y+v*b y+k
  have hg : AnalyticOnNhd ℝ g B := fun y hy =>
    ((analyticAt_const.mul (ha y hy)).add (analyticAt_const.mul (hb y hy))).add analyticAt_const
  have hf : d =ᶠ[𝓝 x] fun y => 1*g y+t*c y+0 := by simpa [g,EventuallyEq] using he
  have hh : ∀ᶠ y in 𝓝 x, u*(μ-σ)*a y+v*(ν-σ)*b y+(-σ*k)+t*(ρ-σ)*c y = 0 := by
    filter_upwards [ho.mem_nhds hx,eventually_eventually_nhds.mpr hf,he] with y hy hy' hy''
    have hl := lap_congr (b:=fun z => 1*g z+t*c z+0) hy'
    rw [lap_affine (hg y hy).contDiffAt (h₃ y hy).contDiffAt,show laplacian g y =
      u*laplacian a y + v*laplacian b y from
        lap_affine (ha y hy).contDiffAt (hb y hy).contDiffAt u v k,
      h.first.2 y hy,h.second.2 y hy,h.third.2 y hy,hd.2 y hy,hy''] at hl
    linear_combination -hl
  obtain ⟨hu,hv,hk,ht⟩ := independent h ho hc hx hr hn hh
  have ha' : AnalyticOnNhd ℝ (fun y => u*a y+v*b y+k+t*c y) B :=
    fun y hy => (hg y hy).add (analyticAt_const.mul (h₃ y hy))
  refine ⟨u,v,k,t,hu,hv,by simpa using hk,ht,?_⟩
  exact fun _ hy => (Reg.eigen_analytic ho hd).eqOn_of_preconnected_of_eventuallyEq
    ha' hc hx he hy

lemma Supported.equivalent (hs : Supported B a b c d μ ν ρ σ)
    (hv : ¬ Constant B d) (hμ : μ ≠ σ) (hν : ν ≠ σ) :
    EquivalentModes B c d ρ σ := by
  obtain ⟨u,v,k,t,hu,hv',hk,ht,he⟩ := hs
  have u₀ := (mul_eq_zero.mp hu).resolve_right (sub_ne_zero.mpr hμ)
  have v₀ := (mul_eq_zero.mp hv').resolve_right (sub_ne_zero.mpr hν)
  have ht₀ : t ≠ 0 := by
    intro hz
    exact hv ⟨k,fun y hy => by simpa [u₀,v₀,hz] using he y hy⟩
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left ht₀)
  exact ⟨he',t,k,ht₀,by rw [he']; exact hk,
    fun y hy => by simpa [u₀,v₀,add_comm] using he y hy⟩

end Heat.Helmholtz.Fiber
