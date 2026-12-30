module

public import Heat.Flows.FlatCriterion
public import Heat.Flows.SnapshotTangent
public import Heat.Flows.SnapshotKilling
public import Heat.Flows.SnapshotOrbit

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

namespace Flat
variable {p : Labels} {D L : Coeff p}

/-- Exact `R_op = 0` curvature filter (`thm:chain-tree(2)`): for any
Bézout completion `S(t)` solving `Normal D L t` with `fit_with`, the
curvature `K(t) = S(t).curvature (basis p 3)` is a polynomial of degree
at most 2 in `t` (in fact at most 1 for the normalized frame), and
`flat (D.Rop L)` holds iff all polynomial coefficients vanish (equivalently
iff `K(0) = 0 ∧ K(1) = 0`). -/
theorem curvature_filter_iff (hq : IsUnit (D.resultant L.a L.b)) :
    ∃ (S : ℝ → System p) (K₀ K₁ K₂ : Row p),
      (∀ t : ℝ, (S t).Normal D L t) ∧
      (∀ t : ℝ, (S t).curvature (basis p 3) =
        K₀ + scalar p t • K₁ + scalar p (t ^ 2) • K₂) ∧
      (flat (D.Rop L) ↔ K₀ = 0 ∧ K₁ = 0 ∧ K₂ = 0) := by
  obtain ⟨r,s,hbez⟩ := bezout hq
  let H (t : ℝ) : Hessian p :=
    let m := scalar p t • basis p 0 - L.c • basis p 1 - L.d • basis p 2
    let u₀ := r • m + L.b • basis p 3
    let v₀ := s • m - L.a • basis p 3
    ⟨u₀,v₀,-(D.a • u₀ + D.b • v₀ + D.c • basis p 1 + D.d • basis p 2)⟩
  have hfit (t : ℝ) : Fit D L t (H t) := fit_with D L r s hbez t
  choose u v hcl using fun t : ℝ => Hessian.complete (H t) ((hfit t).unit hq)
  let S (t : ℝ) : System p := (H t).frame (u t) (v t)
  have hnorm (t : ℝ) : (S t).Normal D L t := (hfit t).normal (hcl t)
  obtain ⟨q,hqu⟩ := hq
  let w : germs p := (↑q⁻¹ : germs p)
  have hw : w * D.resultant L.a L.b = 1 := Units.inv_mul_of_eq hqu
  obtain ⟨a,b,hsp⟩ := split_top ⟨q,hqu⟩ (D.Rop L)
  let m₀ := rest D L (D.Rop L) a b Residual.m
  let n₀ := rest D L (D.Rop L) a b Residual.n
  let u₀ := rest D L (D.Rop L) a b Residual.u
  let v₀ := rest D L (D.Rop L) a b Residual.v
  let m₀base : Row p := -L.c • basis p 1 - L.d • basis p 2
  let xx₀ : Row p := r • m₀base + L.b • basis p 3
  let xy₀ : Row p := s • m₀base - L.a • basis p 3
  let R₀ : Row p := m₀ • xx₀ + n₀ • xy₀ + u₀ • basis p 1 + v₀ • basis p 2
  let R₁ : Row p := a • basis p 1 + b • basis p 2 + (m₀ * r) • basis p 0 + (n₀ * s) • basis p 0
  have hres_aux (t : ℝ) (St : System p) (hn : St.Normal D L t)
      (hxx : St.dx (St.dx (basis p 0)) = xx₀ + scalar p t • (r • basis p 0))
      (hxy : St.dx (St.dy (basis p 0)) = xy₀ + scalar p t • (s • basis p 0)) :
      St.residual (D.Rop L) (basis p 0) = R₀ + scalar p t • R₁ := by
    have he := hn.first
    have hk := hn.second
    have hsplit : St.residual (D.Rop L) (basis p 0) =
        a • St.residual (first D L) (basis p 0) +
        b • St.residual (second D L) (basis p 0) +
        m₀ • St.dx (St.dx (basis p 0)) + n₀ • St.dx (St.dy (basis p 0)) +
        u₀ • basis p 1 + v₀ • basis p 2 := by
      simp only [System.residual,hsp.r,hsp.s,m₀,n₀,u₀,v₀,rest,hn.x,hn.y]
      module
    rw [hsplit,he,hk,hxx,hxy]
    simp only [R₀,R₁]; module
  have hres (t : ℝ) : (S t).residual (D.Rop L) (basis p 0) = R₀ + scalar p t • R₁ :=
    hres_aux t (S t) (hnorm t)
      (by
        rw [(hnorm t).x,System.dx_basis]
        change r • (scalar p t • basis p 0 - L.c • basis p 1 - L.d • basis p 2) +
          L.b • basis p 3 = _
        simp only [xx₀,m₀base]; module)
      (by
        rw [(hnorm t).y,System.dx_basis]
        change s • (scalar p t • basis p 0 - L.c • basis p 1 - L.d • basis p 2) -
          L.a • basis p 3 = _
        simp only [xy₀,m₀base]; module)
  let K₀ : Row p := w • R₀
  let K₁ : Row p := w • R₁
  have hK (t : ℝ) : (S t).curvature (basis p 3) =
      K₀ + scalar p t • K₁ + scalar p (t ^ 2) • 0 := by
    have hid := (hnorm t).identity
    rw [hres t] at hid
    have hm := congrArg (fun z : Row p => w • z) hid.symm
    rw [← mul_smul,hw,one_smul] at hm
    rw [hm,smul_zero,add_zero]; simp only [K₀,K₁]; module
  refine ⟨S,K₀,K₁,0,hnorm,hK,?_⟩
  constructor
  · intro hfl
    have hz (t : ℝ) : K₀ + scalar p t • K₁ = 0 := by
      have h0 := (hnorm t).is_flat ⟨q,hqu⟩ hfl 3
      simpa [hK t] using h0
    have hK0 : K₀ = 0 := by
      simpa [show scalar p 0 = 0 from rfl] using hz 0
    have hK1 : K₁ = 0 := by
      simpa [hK0,show scalar p 1 = 1 from rfl] using hz 1
    exact ⟨hK0,hK1,rfl⟩
  rintro ⟨hK0,hK1,_⟩
  refine (two_parameter ⟨q,hqu⟩ (hnorm 0) (hnorm 1)).mpr ⟨?_,?_⟩
  · intro i; rw [(hnorm 0).only_last,hK 0,hK0,hK1]; simp
  · intro i; rw [(hnorm 1).only_last,hK 1,hK0,hK1]; simp

end Flat
end Reduced

namespace Snapshot
open Heat.Helmholtz

/-- Directional action of a Euclidean Killing field `d + w × x` on a scalar. -/
def killingAction (d w : Point) (f : Scalar) (x : Point) : ℝ :=
  motion d w x ⬝ᵥ gradient f x

/-- Tangential Killing-symmetry operator `T_q(K q_i)` (`thm:chain-tree(3)`). -/
def killingEval (a b : Scalar) (v : Point × Point) (x : Point) : Labels :=
  ![Z a b (killingAction v.1 v.2 a) x, Z a b (killingAction v.1 v.2 b) x]

private lemma killingAction_analytic {f : Scalar} {x : Point}
    (hf : AnalyticAt ℝ f x) (d w : Point) :
    AnalyticAt ℝ (killingAction d w f) x := by
  have hm : AnalyticAt ℝ (motion d w) x := anaMotion d w x
  have hg := anaGrad hf
  have hc (i : Fin 3) : AnalyticAt ℝ (fun y => motion d w y i * gradient f y i) x :=
    (anaCoord hm i).mul (anaCoord hg i)
  have heq : killingAction d w f =
      fun y => motion d w y 0 * gradient f y 0 + motion d w y 1 * gradient f y 1 +
        motion d w y 2 * gradient f y 2 := by
    funext y; simp [killingAction,dotProduct,Fin.sum_univ_three]
  rw [heq]; exact ((hc 0).add (hc 1)).add (hc 2)

/-- Linear evaluation of `T_q(K q_i)` at points of an analytic domain `B`. -/
def killingMap {B : Set Point} {a b : Scalar}
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) :
    (Point × Point) →ₗ[ℝ] (B → Labels) where
  toFun v x := killingEval a b v x.val
  map_add' u v := by
    funext x i
    have hact (f : Scalar) :
        killingAction (u.1 + v.1) (u.2 + v.2) f =
          killingAction u.1 u.2 f + killingAction v.1 v.2 f := by
      funext y
      simp only [killingAction,motion,map_add,LinearMap.add_apply,add_dotProduct,Pi.add_apply]
      ring
    have hz (f : Scalar) (hf : AnalyticAt ℝ f x.val) :
        Z a b (killingAction (u.1 + v.1) (u.2 + v.2) f) x.val =
          Z a b (killingAction u.1 u.2 f) x.val + Z a b (killingAction v.1 v.2 f) x.val := by
      rw [hact,Z,Z,Z,fderiv_add (killingAction_analytic hf u.1 u.2).differentiableAt
        (killingAction_analytic hf v.1 v.2).differentiableAt]
      rfl
    fin_cases i
    · exact hz a (ha x.val x.property)
    · exact hz b (hb x.val x.property)
  map_smul' c v := by
    funext x i
    have hact (f : Scalar) :
        killingAction (c • v.1) (c • v.2) f = fun y => c * killingAction v.1 v.2 f y := by
      funext y
      simp only [killingAction,motion,map_smul,LinearMap.smul_apply,
        ← smul_add,smul_dotProduct,smul_eq_mul]
    have hz (f : Scalar) (hf : AnalyticAt ℝ f x.val) :
        Z a b (killingAction (c • v.1) (c • v.2) f) x.val =
          c * Z a b (killingAction v.1 v.2 f) x.val := by
      rw [hact,Z,Z,((killingAction_analytic hf v.1 v.2).differentiableAt.hasFDerivAt.const_mul c).fderiv]
      rfl
    fin_cases i
    · exact hz a (ha x.val x.property)
    · exact hz b (hb x.val x.property)

/-- Finite sample matrix `M_{K,N}` evaluating `T_q(K q_i)` at `N` points of `B`. -/
def sampleKilling {B : Set Point} {a b : Scalar} {N : ℕ}
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (pts : Fin N → B) : (Point × Point) →ₗ[ℝ] (Fin N → Labels) where
  toFun v j := killingMap ha hb v (pts j)
  map_add' u v := by funext j; exact congrFun ((killingMap ha hb).map_add u v) (pts j)
  map_smul' c v := by funext j; exact congrFun ((killingMap ha hb).map_smul c v) (pts j)

/-- Exact Killing-symmetry filter on connected arcs (`thm:chain-tree(3)`):
for a regular `C²` chart with analytic labels `a, b` on `B`, the Killing
derivatives `K a, K b` are constant on every connected fibre arc iff
`T_q(K a) ≡ 0` and `T_q(K b) ≡ 0` on `B`. -/
theorem killing_filter_iff {B : Set Point} {a b : Scalar}
    (h : Chart B a b) (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (d w : Point) :
    (basicOnArcs a b B (killingAction d w a) ∧ basicOnArcs a b B (killingAction d w b)) ↔
      ∀ x ∈ B, killingEval a b (d,w) x = 0 := by
  constructor
  · rintro ⟨hba,hbb⟩ x hx
    funext i; fin_cases i
    · exact Z_of_arc_constant h.dom hx (ha x hx) (hb x hx) (killingAction_analytic (ha x hx) d w)
        (fun y hy => hba x hx y hy x (mem_arc a b hx))
    · exact Z_of_arc_constant h.dom hx (ha x hx) (hb x hx) (killingAction_analytic (hb x hx) d w)
        (fun y hy => hbb x hx y hy x (mem_arc a b hx))
  intro hz
  have aux (f : Scalar) (hf : AnalyticOnNhd ℝ f B)
      (hzf : ∀ x ∈ B, Z a b f x = 0) : basicOnArcs a b B f := by
    intro p hp x hx y hy
    have hconst (z : Point) (hzB : z ∈ B) :
        ∀ᶠ q in 𝓝 z, a q = a z → b q = b z → f q = f z := by
      obtain ⟨i,hi⟩ := regular_coordinate (h.reg z hzB)
      let c : Scalar := fun q => q i
      have hc : ContDiffAt ℝ 2 c z := by unfold c; fun_prop
      obtain ⟨F,_,_,hl,_⟩ := chart_inverse (h.left z hzB) (h.right z hzB) hc hi
      obtain ⟨γ,hγ,hγs,hγm⟩ := local_parameter h.dom hzB (h.left z hzB) (h.right z hzB) hc hi
      have hγd : ∀ᶠ t in 𝓝 (z i), DifferentiableAt ℝ γ t :=
        (hγs.eventually (by decide)).mono fun _ ht => ht.differentiableAt (by decide)
      have hγB : ∀ᶠ t in 𝓝 (z i), γ t ∈ B := hγm.mono fun _ ht => (on_arc ht.1).1
      have hγc : ∀ᶠ t in 𝓝 (z i), c (γ t) = t := hγm.mono fun _ ht => ht.2
      have hγ_par : ∀ᶠ t in 𝓝 (z i),
          gradient a (γ t) ⬝ᵥ deriv γ t = 0 ∧ gradient b (γ t) ⬝ᵥ deriv γ t = 0 ∧
            deriv γ t ≠ 0 := by
        filter_upwards [hγd,hγm.eventually_nhds,hγB,hγc.eventually_nhds] with t hd hm hB hc'
        have hda : HasDerivAt (a ∘ γ) 0 t :=
          (hasDerivAt_const t (a z)).congr_of_eventuallyEq
            (hm.mono fun _ hr => (on_arc hr.1).2.1)
        have hdb : HasDerivAt (b ∘ γ) 0 t :=
          (hasDerivAt_const t (b z)).congr_of_eventuallyEq
            (hm.mono fun _ hr => (on_arc hr.1).2.2)
        have hca : gradient a (γ t) ⬝ᵥ deriv γ t = 0 := by
          have := ((ha _ hB).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique hda
          rwa [derivative_dot (ha _ hB).differentiableAt] at this
        have hcb : gradient b (γ t) ⬝ᵥ deriv γ t = 0 := by
          have := ((hb _ hB).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).unique hdb
          rwa [derivative_dot (hb _ hB).differentiableAt] at this
        have hci : deriv γ t i = 1 := by
          have hid := (hasDerivAt_id' t).congr_of_eventuallyEq hc'
          exact (hasDerivAt_pi.mp hd.hasDerivAt i).unique hid
        exact ⟨hca,hcb,fun hz0 => zero_ne_one
          (show (0 : ℝ) = 1 from (congrFun hz0 i).symm.trans hci)⟩
      have hγ_hl : ∀ᶠ t in 𝓝 (z i), F (tripleMap a b c (γ t)) = γ t :=
        (show Tendsto γ (𝓝 (z i)) (𝓝 z) by
          have := hγs.continuousAt.tendsto
          rwa [show c z = z i from rfl,hγ] at this).eventually hl
      have hγ_all := hγB.and (hγd.and (hγm.and (hγ_hl.and (hγc.and hγ_par))))
      obtain ⟨l,r,h0,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hγ_all
      have hdf (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt (f ∘ γ) 0 t := by
        obtain ⟨hB,hd,_,_,_,hca,hcb,hne⟩ := hsub ht
        have hcr : deriv γ t ⨯₃ tangent a b (γ t) = 0 := by
          rw [tangent,← cross_anticomm,cross_cross_eq_smul_sub_smul,hca,hcb]; simp
        obtain ⟨k,hk⟩ := parallel hcr hne
        have hkne : k ≠ 0 := fun hk0 =>
          h.reg _ hB (by change tangent a b (γ t) = 0; rw [hk,hk0,zero_smul])
        have hd0 := (hf _ hB).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
        apply hd0.congr_deriv
        change fderiv ℝ f (γ t) (deriv γ t) = 0
        have heq := congrArg (fun v => fderiv ℝ f (γ t) v) hk
        have hzt : fderiv ℝ f (γ t) (tangent a b (γ t)) = 0 := hzf _ hB
        rw [hzt,map_smul,smul_eq_mul] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left hkne
      filter_upwards [hl,(continuous_apply i).continuousAt (isOpen_Ioo.mem_nhds h0)] with q hq hqi ha' hb'
      obtain ⟨_,_,harc,hFl,hct,_⟩ := hsub hqi
      have hq_eq : γ (q i) = q := by
        have htrip : tripleMap a b c (γ (q i)) = tripleMap a b c q := by
          rw [tripleMap,tripleMap,(on_arc harc.1).2.1,(on_arc harc.1).2.2,ha',hb',hct]
        exact hFl.symm.trans ((congrArg F htrip).trans hq)
      have hcval := constant_on_interval isOpen_Ioo isPreconnected_Ioo hdf (q i) hqi (z i) h0
      rw [Function.comp_apply,Function.comp_apply,hγ,hq_eq] at hcval
      exact hcval
    have step (q) (hq : q ∈ arc a b B p) :
        ∀ᶠ r in 𝓝[arc a b B p] q, f q = f p ↔ f r = f p := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hconst q (on_arc hq).1),
        self_mem_nhdsWithin] with r hr hrp
      rw [arc_eq hq] at hrp
      have he := hr (on_arc hrp).2.1 (on_arc hrp).2.2
      exact ⟨fun h1 => he.trans h1,fun h1 => he.symm.trans h1⟩
    exact (propagate (P := fun q => f q = f p) isPreconnected_connectedComponentIn step
      (mem_arc a b hp) rfl x hx).trans
      (propagate (P := fun q => f q = f p) isPreconnected_connectedComponentIn step
      (mem_arc a b hp) rfl y hy).symm
  exact ⟨aux _ (fun x hx => killingAction_analytic (ha x hx) d w) (fun x hx => congrFun (hz x hx) 0),
    aux _ (fun x hx => killingAction_analytic (hb x hx) d w) (fun x hx => congrFun (hz x hx) 1)⟩

/-- Finite Killing-rank-6 asymmetry certificate (`thm:chain-tree(3)`):
if the sample matrix `M_{K,N}` at finitely many points of `B` has rank 6,
then no nonzero Euclidean Killing field preserves `{a = const, b = const}`
infinitesimally on `B`. -/
theorem asymmetry_of_rank_six {B : Set Point} {a b : Scalar} {N : ℕ}
    (h : Chart B a b) (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (pts : Fin N → B)
    (hrk : Module.finrank ℝ (LinearMap.range (sampleKilling ha hb pts)) = 6) :
    ∀ d w : Point,
      basicOnArcs a b B (killingAction d w a) →
      basicOnArcs a b B (killingAction d w b) →
      d = 0 ∧ w = 0 := by
  have hdom : Module.finrank ℝ (Point × Point) = 6 := by
    rw [Module.finrank_prod]; simp [Point]
  have hker : LinearMap.ker (sampleKilling ha hb pts) = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (sampleKilling ha hb pts)
    rw [hrk,hdom] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  intro d w hba hbb
  have hz := (killing_filter_iff h ha hb d w).mp ⟨hba,hbb⟩
  have hmem : (d,w) ∈ LinearMap.ker (sampleKilling ha hb pts) := by
    rw [LinearMap.mem_ker]; funext j; exact hz (pts j).val (pts j).property
  rw [hker,Submodule.mem_bot] at hmem
  exact Prod.mk.inj hmem

end Snapshot
end Heat.Flows