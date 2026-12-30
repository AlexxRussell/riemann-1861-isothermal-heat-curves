module

public import Heat.Flows.FlatCompletion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

variable {U : Set Labels} {u v : Row p} {r s k : germs p} {H : Hessian p}

variable {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}
    {M N : Law} {w : Labels → State}


lemma matrix_on {C : Table p} (hc : WideTable U C) :
    ∃ A, Represents A C ∧ AnalyticOnNhd ℝ A U := by
  choose G ha hb using fun i j => hc i j
  refine ⟨fun z i j => G i j z,⟨analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr fun j => ha i j,fun i j => ?_⟩,?_⟩
  · exact (germ_eq (ha i j)).trans (hb i j).1
  intro z hz
  exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => (hb i j).2 _ hz

lemma coefficients_on (hm : ∀ z ∈ U, Analytic M z) (hp : p ∈ U) :
    WideCoeffs U (M.coeff p) := by
  have h := hm p hp
  exact ⟨⟨_,h.a,(germ_eq h.a).symm,fun _ hz => (hm _ hz).a⟩,
    ⟨_,h.b,(germ_eq h.b).symm,fun _ hz => (hm _ hz).b⟩,
    ⟨_,h.c,(germ_eq h.c).symm,fun _ hz => (hm _ hz).c⟩,
    ⟨_,h.d,(germ_eq h.d).symm,fun _ hz => (hm _ hz).d⟩⟩

theorem wide_frame (hd : WideCoeffs U D) (hl : WideCoeffs U L)
    (hr : Wide U r) (hs : Wide U s) (hk : Wide U k)
    (hq : L.a*r + L.b*s = 1) (he : k*D.resultant L.a L.b = 1) (t : ℝ) :
    ∃ S : System p, S.Normal D L t ∧ WideTable U S.horizontal ∧ WideTable U S.vertical := by
  obtain ⟨H,hf,ha⟩ := wide_fit hd hl hr hs hq t
  have hh : k * ((-H.xy 3)^2 + H.xx 3 * (-H.yy 3)) = 1 := by
    rw [hf.xx,hf.xy,hf.yy]
    convert he using 1
    unfold Coeff.resultant
    ring
  obtain ⟨u,v,hc,hu,hv⟩ := wide_complete ha hk hh
  exact ⟨_,hf.normal hc,ha.frame hu hv⟩

/-- One connected neighbourhood carries every member of the real pencil. -/
theorem common_domain (hm : Analytic M p) (hn : Analytic N p)
    (h : IsUnit ((M.coeff p).resultant (N.coeff p).a (N.coeff p).b)) :
    ∃ U ∈ 𝓝 p, IsPreconnected U ∧ (∀ z ∈ U, Analytic M z) ∧ (∀ z ∈ U, Analytic N z) ∧
      ∀ t : ℝ, ∃ (S : System p) (A B : Labels → Array4), S.Normal (M.coeff p) (N.coeff p) t ∧
        Represents A S.horizontal ∧ Represents B S.vertical ∧
        AnalyticOnNhd ℝ A U ∧ AnalyticOnNhd ℝ B U := by
  obtain ⟨r,s,he⟩ := bezout (D := M.coeff p) (L := N.coeff p) h
  obtain ⟨w,hw⟩ := h
  obtain ⟨R,hR,er⟩ := rep r
  obtain ⟨T,hT,es⟩ := rep s
  obtain ⟨K,hK,ek⟩ := rep (↑w⁻¹ : germs p)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hm.near.and (hn.near.and
    (hR.eventually_analyticAt.and (hT.eventually_analyticAt.and hK.eventually_analyticAt))))
  let U := Metric.ball p δ
  have hp : p ∈ U := Metric.mem_ball_self hδ
  have hd : ∀ z ∈ U, Analytic M z := fun _ hz => (hb hz).1
  have hl : ∀ z ∈ U, Analytic N z := fun _ hz => (hb hz).2.1
  have hr : Wide U r := ⟨R,hR,er,fun _ hz => (hb hz).2.2.1⟩
  have hs : Wide U s := ⟨T,hT,es,fun _ hz => (hb hz).2.2.2.1⟩
  have hk : Wide U (↑w⁻¹ : germs p) := ⟨K,hK,ek,fun _ hz => (hb hz).2.2.2.2⟩
  refine ⟨U,Metric.ball_mem_nhds _ hδ,(convex_ball p δ).isPreconnected,hd,hl,?_⟩
  intro t
  obtain ⟨S,hn,hu,hv⟩ := wide_frame (coefficients_on hd hp) (coefficients_on hl hp)
    hr hs hk he (Units.inv_mul_of_eq hw) t
  obtain ⟨A,ha,ha'⟩ := matrix_on hu
  obtain ⟨B,hb,hb'⟩ := matrix_on hv
  exact ⟨S,A,B,hn,ha,hb,ha',hb'⟩

end Flat
end Reduced
end Heat.Flows
