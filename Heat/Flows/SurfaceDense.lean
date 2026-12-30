module

public import Heat.Flows.SurfaceGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology ContDiff

namespace Snapshot
open Heat.Helmholtz

variable {B : Set Point} {I D : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

/-- Independence of `E_rel` from the choice of dense time subset
`D ⊆ I` (`thm:surfaces(1)`): for any `D ⊆ I` with `I ⊆ closure D`,
`ERel u D B x y ↔ ERel u I B x y`. -/
theorem ERel.indep_dense (h : System B I a b u) (hd : D ⊆ I) (hc : I ⊆ closure D)
    {x y : Point} :
    ERel u D B x y ↔ ERel u I B x y := by
  constructor
  · rintro ⟨hx,hy,t₁,ht₁D,t₂,ht₂D,U,V,W,hUo,hVo,hWo,hxU,hyV,hUB,hVB,hp,hpW,hUW,hVW,hfac⟩
    have ht₁ : t₁ ∈ I := hd ht₁D
    have ht₂ : t₂ ∈ I := hd ht₂D
    have h1x := h.analytic t₁ ht₁ x hx
    have h2x := h.analytic t₂ ht₂ x hx
    have h1y := h.analytic t₁ ht₁ y hy
    have h2y := h.analytic t₂ ht₂ y hy
    obtain ⟨σx,hσx_ana,hσx0,hσxr⟩ := analytic_pair_section h1x h2x (hUW x hxU).1
    obtain ⟨σy,hσy_ana,hσy0,hσyr⟩ := analytic_pair_section h1y h2y (hVW y hyV).1
    let U₀ : Set Point := {z ∈ B | regular (u t₁) (u t₂) z}
    have hU₀o : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun z hz =>
      Filter.inter_mem (h.dom.mem_nhds hz.1)
        ((anaTangent (h.analytic t₁ ht₁ z hz.1) (h.analytic t₂ ht₂ z hz.1)).continuousAt.eventually_ne hz.2)
    have hch₀ : Chart U₀ (u t₁) (u t₂) :=
      ⟨hU₀o,fun z hz => (h.analytic t₁ ht₁ z hz.1).contDiffAt,
        fun z hz => (h.analytic t₂ ht₂ z hz.1).contDiffAt,fun _ hz => hz.2⟩
    obtain ⟨Vx,hVx,hVx_same⟩ := hch₀.near_diagonal ⟨hx,(hUW x hxU).1⟩
    obtain ⟨Vy,hVy,hVy_same⟩ := hch₀.near_diagonal ⟨hy,(hVW y hyV).1⟩
    have hσy_a' : AnalyticAt ℝ σy (pair (u t₁) (u t₂) x) := hp ▸ hσy_ana
    have hσy0' : σy (pair (u t₁) (u t₂) x) = y := by rw [hp]; exact hσy0
    have hσyr' : pair (u t₁) (u t₂) ∘ σy =ᶠ[𝓝 (pair (u t₁) (u t₂) x)] id := hp ▸ hσyr
    have hgoodW : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x),
        q ∈ W ∧
        AnalyticAt ℝ σx q ∧ σx q ∈ U ∧ σx q ∈ Vx ∧ (pair (u t₁) (u t₂) ∘ σx) q = q ∧
        AnalyticAt ℝ σy q ∧ σy q ∈ V ∧ σy q ∈ Vy ∧ (pair (u t₁) (u t₂) ∘ σy) q = q :=
      Filter.Eventually.and (hWo.mem_nhds hpW)
        (Filter.Eventually.and hσx_ana.eventually_analyticAt
          (Filter.Eventually.and
            (hσx_ana.continuousAt.eventually (by rw [hσx0]; exact hUo.mem_nhds hxU))
            (Filter.Eventually.and
              (hσx_ana.continuousAt.eventually (by rw [hσx0]; exact hVx))
              (Filter.Eventually.and hσxr
                (Filter.Eventually.and hσy_a'.eventually_analyticAt
                  (Filter.Eventually.and
                    (hσy_a'.continuousAt.eventually (by rw [hσy0']; exact hVo.mem_nhds hyV))
                    (Filter.Eventually.and
                      (hσy_a'.continuousAt.eventually (by rw [hσy0']; exact hVy))
                      hσyr')))))))
    obtain ⟨W',hW'sub,hW'o,hpW'⟩ := mem_nhds_iff.mp hgoodW
    have hpcx := pair_continuous h1x.continuousAt h2x.continuousAt
    have hpcy := pair_continuous h1y.continuousAt h2y.continuousAt
    have hgoodU : ∀ᶠ z in 𝓝 x, z ∈ U ∧ z ∈ Vx ∧ pair (u t₁) (u t₂) z ∈ W' :=
      Filter.Eventually.and (hUo.mem_nhds hxU)
        (Filter.Eventually.and hVx (hpcx.eventually (hW'o.mem_nhds hpW')))
    have hgoodV : ∀ᶠ z in 𝓝 y, z ∈ V ∧ z ∈ Vy ∧ pair (u t₁) (u t₂) z ∈ W' :=
      Filter.Eventually.and (hVo.mem_nhds hyV)
        (Filter.Eventually.and hVy (hpcy.eventually (by rw [← hp]; exact hW'o.mem_nhds hpW')))
    obtain ⟨U',hU'sub,hU'o,hxU'⟩ := mem_nhds_iff.mp hgoodU
    obtain ⟨V',hV'sub,hV'o,hyV'⟩ := mem_nhds_iff.mp hgoodV
    refine ⟨hx,hy,t₁,ht₁,t₂,ht₂,U',V',W',hU'o,hV'o,hW'o,hxU',hyV',
      fun z hz => hUB (hU'sub hz).1,fun z hz => hVB (hV'sub hz).1,hp,hpW',
      fun z hz => ⟨(hUW z (hU'sub hz).1).1,(hU'sub hz).2.2⟩,
      fun z hz => ⟨(hVW z (hV'sub hz).1).1,(hV'sub hz).2.2⟩,fun t ht => ?_⟩
    let ft : Labels → ℝ := u t ∘ σx
    have hagree (q : Labels) (hq : q ∈ W') : u t (σx q) = u t (σy q) := by
      obtain ⟨_,_,hσxU,_,hσxq,_,hσyV,_,hσyq⟩ := hW'sub hq
      have hcx_t : ContinuousAt (fun s => u s (σx q)) t :=
        (h.heat.field t ht (σx q) (hUB hσxU)).comp (f := fun s => (s,σx q)) (x := t) (by fun_prop)
      have hcy_t : ContinuousAt (fun s => u s (σy q)) t :=
        (h.heat.field t ht (σy q) (hVB hσyV)).comp (f := fun s => (s,σy q)) (x := t) (by fun_prop)
      by_contra hne
      have hopen : ∀ᶠ s in 𝓝 t, u s (σx q) ≠ u s (σy q) :=
        (hcx_t.sub hcy_t).eventually_ne (sub_ne_zero.mpr hne) |>.mono fun _ hs he => hs (sub_eq_zero.mpr he)
      obtain ⟨s,hs_ne,hsD⟩ := mem_closure_iff_nhds.mp (hc ht) _ hopen
      obtain ⟨fs,_,hfsx,hfsy⟩ := hfac s hsD
      apply hs_ne
      calc u s (σx q) = fs (pair (u t₁) (u t₂) (σx q)) := hfsx hσxU
        _ = fs q := by rw [show pair (u t₁) (u t₂) (σx q) = q from hσxq]
        _ = fs (pair (u t₁) (u t₂) (σy q)) := by rw [show pair (u t₁) (u t₂) (σy q) = q from hσyq]
        _ = u s (σy q) := (hfsy hσyV).symm
    refine ⟨ft,fun q hq => AnalyticAt.comp (g := u t) (f := σx)
        (h.analytic t ht (σx q) (hUB (hW'sub hq).2.2.1)) (hW'sub hq).2.1,
      fun z hz => ?_,fun z hz => ?_⟩
    · obtain ⟨hzU,hzVx,hzW'⟩ := hU'sub hz
      obtain ⟨_,_,hσxU,hσxVx,hσxq,_,_,_,_⟩ := hW'sub hzW'
      have hzU₀ : z ∈ U₀ := ⟨hUB hzU,(hUW z hzU).1⟩
      have hσxU₀ : σx (pair (u t₁) (u t₂) z) ∈ U₀ := ⟨hUB hσxU,(hUW _ hσxU).1⟩
      have hch := h.toChart.change (h.smooth ht₁) (h.smooth ht₂) (h.basic t₁ ht₁)
        (h.basic t₂ ht₂) hzU₀.1 hzU₀.2
      have hs_arc : σx (pair (u t₁) (u t₂) z) ∈ arc (u t₁) (u t₂) U₀ z :=
        hVx_same z hzVx _ hσxVx hσxq.symm
      have hs_ab : σx (pair (u t₁) (u t₂) z) ∈ arc a b B z := by
        rw [hch.1]; exact arc_subset (fun _ (hw : _ ∈ U₀) => hw.1) hzU₀ hs_arc
      exact h.basic t ht z hzU₀.1 z (mem_arc a b hzU₀.1) _ hs_ab
    · obtain ⟨hzV,hzVy,hzW'⟩ := hV'sub hz
      obtain ⟨_,_,_,_,_,_,hσyV,hσyVy,hσyq⟩ := hW'sub hzW'
      have hzU₀ : z ∈ U₀ := ⟨hVB hzV,(hVW z hzV).1⟩
      have hch := h.toChart.change (h.smooth ht₁) (h.smooth ht₂) (h.basic t₁ ht₁)
        (h.basic t₂ ht₂) hzU₀.1 hzU₀.2
      have hs_arc : σy (pair (u t₁) (u t₂) z) ∈ arc (u t₁) (u t₂) U₀ z :=
        hVy_same z hzVy _ hσyVy hσyq.symm
      have hs_ab : σy (pair (u t₁) (u t₂) z) ∈ arc a b B z := by
        rw [hch.1]; exact arc_subset (fun _ (hw : _ ∈ U₀) => hw.1) hzU₀ hs_arc
      have h1 : u t z = u t (σy (pair (u t₁) (u t₂) z)) :=
        h.basic t ht z hzU₀.1 z (mem_arc a b hzU₀.1) _ hs_ab
      exact h1.trans (hagree _ hzW').symm
  · intro hxy
    obtain ⟨s₁,hs₁,s₂,hs₂,hr⟩ := h.sample hxy.1 hd hc
    obtain ⟨_,hp_eq,U,V,W,hUo,hVo,hWo,hxU,hyV,hUB,hVB,hpW,hUW,hVW,hfac⟩ :=
      hxy.switch_pair h (hd hs₁) (hd hs₂) hr
    exact ⟨hxy.1,hxy.2.1,s₁,hs₁,s₂,hs₂,U,V,W,hUo,hVo,hWo,hxU,hyV,hUB,hVB,hp_eq,hpW,hUW,hVW,
      fun t ht => hfac t (hd ht)⟩

end Snapshot
end Heat.Flows
