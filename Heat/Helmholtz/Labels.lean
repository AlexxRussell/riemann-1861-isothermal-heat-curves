module

public import Heat.Helmholtz.Adapted

@[expose] public section

/-! The action on two labels determines the horizontal components of
each Lie bracket. No coordinate neighbourhood needs to be chosen. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Triad

structure Labels (m : Triad) (a b u v : Scalar) (x : Point) : Prop where
  ax : AnalyticAt ℝ m.X x
  ay : AnalyticAt ℝ m.Y x
  av : AnalyticAt ℝ m.V x
  as' : AnalyticAt ℝ m.s x
  basis : ∀ᶠ y in 𝓝 x, Scaled (m.X y) (m.Y y) (m.V y) (m.s y)
  ba : Basic m.V x a
  bb : Basic m.V x b
  bu : Basic m.V x u
  bv : Basic m.V x v
  ne : v x ≠ 0
  xa : adv m.X a =ᶠ[𝓝 x] 1
  ya : adv m.Y a =ᶠ[𝓝 x] 0
  xb : adv m.X b =ᶠ[𝓝 x] u
  yb : adv m.Y b =ᶠ[𝓝 x] v

namespace Labels

variable {m : Triad} {a b u v : Scalar} {x : Point}

lemma near (h : m.Labels a b u v x) : ∀ᶠ y in 𝓝 x, m.Labels a b u v y := by
  filter_upwards [h.ax.eventually_analyticAt,h.ay.eventually_analyticAt,h.av.eventually_analyticAt,
    h.as'.eventually_analyticAt,eventually_eventually_nhds.mpr h.basis,
    h.ba.near,h.bb.near,h.bu.near,h.bv.near,h.bv.ana.continuousAt.eventually_ne h.ne,
    eventually_eventually_nhds.mpr h.xa,eventually_eventually_nhds.mpr h.ya,
    eventually_eventually_nhds.mpr h.xb,eventually_eventually_nhds.mpr h.yb]
    with y a b c d e f g i j k l n o p
  exact ⟨a,b,c,d,e,f,g,i,j,k,l,n,o,p⟩

lemma frame (h : m.Labels a b u v x) : Scaled (m.X x) (m.Y x) (m.V x) (m.s x) :=
  h.basis.self_of_nhds

lemma component (h : m.Labels a b u v x) {z : Point} (ha : D z a x = 0) :
    z = ((z ⬝ᵥ m.Y x)/m.s x) • m.Y x + (z ⬝ᵥ m.V x) • m.V x := by
  rw [h.frame.split z,blend,D_vec_add,D_vec_add,D_vec_smul,D_vec_smul,D_vec_smul,
    show D (m.X x) a x = 1 from h.xa.eq_of_nhds,
    show D (m.Y x) a x = 0 from h.ya.eq_of_nhds,
    show D (m.V x) a x = 0 from h.ba.zero,smul_eq_mul,mul_one,smul_zero,smul_zero,
    add_zero,add_zero] at ha
  exact (h.frame.split z).trans (by rw [blend,ha,zero_smul,zero_add])

lemma vertical (h : m.Labels a b u v x) {z : Point} (ha : D z a x = 0) (hb : D z b x = 0) :
    z = (z ⬝ᵥ m.V x) • m.V x := by
  have hz := h.component ha
  rw [hz,D_vec_add,D_vec_smul,D_vec_smul,show D (m.V x) b x = 0 from h.bb.zero,
    show D (m.Y x) b x = v x from h.yb.eq_of_nhds,smul_zero,add_zero,smul_eq_mul] at hb
  exact hz.trans (by rw [(mul_eq_zero.mp hb).resolve_right h.ne,zero_smul,zero_add])

lemma constant_action {W Z : Field3} {f : Scalar} {r t : ℝ}
    (hw : AnalyticAt ℝ W x) (hz : AnalyticAt ℝ Z x) (hf : AnalyticAt ℝ f x)
    (hr : adv W f =ᶠ[𝓝 x] fun _ => r) (ht : adv Z f =ᶠ[𝓝 x] fun _ => t) :
    D (bracket W Z x) f x = 0 := by
  rw [← adv_comm hw hz hf,(adv_congr W ht).eq_of_nhds,(adv_congr Z hr).eq_of_nhds]
  simp only [adv,D_const,sub_zero]

lemma basic_action {V W : Field3} {f g : Scalar}
    (hv : AnalyticAt ℝ V x) (hw : AnalyticAt ℝ W x) (hf : Basic V x f)
    (hg : Basic V x g) (he : adv W f =ᶠ[𝓝 x] g) : D (bracket V W x) f x = 0 := by
  rw [← adv_comm hv hw hf.ana,(adv_congr V he).eq_of_nhds,
    (adv_congr W hf.flat).eq_of_nhds,hg.zero,show adv W (0:Scalar) x = 0 from D_const _ _ _,
    sub_zero]

lemma xy (h : m.Labels a b u v x) : bracket m.X m.Y x =
    m.H x • m.Y x + (2*m.s x*m.J x) • m.V x := by
  have he := h.component (constant_action (r:=1) (t:=0) h.ax h.ay h.ba.ana h.xa h.ya)
  rw [J,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h.frame.ne)]
  exact he

lemma adapted (h : m.Labels a b u v x) : m.Adapted a b u v x :=
  ⟨⟨h.ax,h.ay,h.av,h.as',h.basis,
    h.near.mono fun _ hy => hy.vertical
      (constant_action (r:=0) (t:=1) hy.av hy.ax hy.ba.ana hy.ba.flat hy.xa)
      (basic_action hy.av hy.ax hy.bb hy.bu hy.xb),
    h.near.mono fun _ hy => hy.vertical
      (constant_action (r:=0) (t:=0) hy.av hy.ay hy.ba.ana hy.ba.flat hy.ya)
      (basic_action hy.av hy.ay hy.bb hy.bv hy.yb),
    h.near.mono fun _ hy => hy.xy⟩,h.ba,h.bb,h.bu,h.bv,h.ne,h.xa,h.ya,h.xb,h.yb⟩

end Labels

end Triad

end Heat.Helmholtz.Fiber
