module

public import Heat.Helmholtz.FrameTrace

@[expose] public section

/-! In a frame adapted to a pair of functions, the Laplacians
supply the drift. Basic Laplacians must be zero wherever the frame
scale varies along fibres and its two shape parameters are basic. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Triad

def remainder (m : Triad) (u v : Scalar) := (0 - (adv m.X u + adv m.Y v)) / v

def transverse (a b u v : Scalar) := (laplacian b - u*laplacian a)/v

structure Adapted (m : Triad) (a b u v : Scalar) (x : Point) : Prop where
  shape : m.Shape x
  ba : Basic m.V x a
  bb : Basic m.V x b
  bu : Basic m.V x u
  bv : Basic m.V x v
  ne : v x ≠ 0
  xa : adv m.X a =ᶠ[𝓝 x] 1
  ya : adv m.Y a =ᶠ[𝓝 x] 0
  xb : adv m.X b =ᶠ[𝓝 x] u
  yb : adv m.Y b =ᶠ[𝓝 x] v

namespace Adapted

variable {m : Triad} {a b u v : Scalar} {x : Point}

lemma near (h : m.Adapted a b u v x) : ∀ᶠ y in 𝓝 x, m.Adapted a b u v y := by
  filter_upwards [h.shape.near,h.ba.near,h.bb.near,h.bu.near,h.bv.near,
    h.bv.ana.continuousAt.eventually_ne h.ne,eventually_eventually_nhds.mpr h.xa,
    eventually_eventually_nhds.mpr h.ya,eventually_eventually_nhds.mpr h.xb,
    eventually_eventually_nhds.mpr h.yb] with y a b c d e f g i j k
  exact ⟨a,b,c,d,e,f,g,i,j,k⟩

lemma connection (h : m.Adapted a b u v x) :
    m.H x = (adv m.X v x - adv m.Y u x) / v x := by
  have he := adv_comm h.shape.ax h.shape.ay h.bb.ana
  rw [h.shape.xy.self_of_nhds,D_vec_add,D_vec_smul,D_vec_smul,
    show D (m.V x) b x = 0 from h.bb.zero,
    show D (m.Y x) b x = v x from h.yb.eq_of_nhds,
    smul_zero,add_zero,smul_eq_mul,(adv_congr m.X h.yb).eq_of_nhds,
    (adv_congr m.Y h.xb).eq_of_nhds] at he
  exact (eq_div_iff h.ne).mpr he.symm

lemma bH (h : m.Adapted a b u v x) : Basic m.V x m.H :=
  (((h.shape.x_basic h.bv).sub (h.shape.y_basic h.bu)).div h.bv h.ne).congr
    (h.near.mono fun _ hy => hy.connection.symm)

lemma bK (h : m.Adapted a b u v x) : Basic m.V x (m.remainder u v) :=
  ((Basic.const m.V x 0).sub ((h.shape.x_basic h.bu).add
    (h.shape.y_basic h.bv))).div h.bv h.ne

lemma left (h : m.Adapted a b u v x) : m.p x = m.s x*laplacian a x+m.H x := by
  have he := h.shape.lap h.ba
  rw [(adv_congr m.X h.xa).eq_of_nhds,(adv_congr m.Y h.ya).eq_of_nhds,
    h.xa.eq_of_nhds,h.ya.eq_of_nhds,
    show adv m.X (1:Scalar) x = 0 from D_const _ _ _,
    show adv m.Y (0:Scalar) x = 0 from D_const _ _ _,Pi.zero_apply,Pi.one_apply] at he
  linear_combination -he

lemma right (h : m.Adapted a b u v x) :
    m.q x = m.s x*transverse a b u v x + m.remainder u v x := by
  have he := h.shape.lap h.bb
  rw [(adv_congr m.X h.xb).eq_of_nhds,(adv_congr m.Y h.yb).eq_of_nhds,
    h.xb.eq_of_nhds,h.yb.eq_of_nhds,h.left] at he
  simp only [transverse,remainder,Pi.div_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.zero_apply]
  have hn := h.ne
  field_simp
  linear_combination -he

theorem harmonic (h : m.Adapted a b u v x) (hs : adv m.V m.s x ≠ 0)
    (ha : Basic m.V x (laplacian a)) (hb : Basic m.V x (laplacian b)) :
    laplacian a x = 0 ∧ laplacian b x = 0 := by
  have hd : m.Drift (laplacian a) (transverse a b u v) (m.remainder u v) x :=
    ⟨h.shape,hs,ha,(hb.sub (h.bu.mul ha)).div h.bv h.ne,h.bK,h.bH,
      h.near.mono fun _ hy => hy.left,h.near.mono fun _ hy => hy.right⟩
  obtain ⟨hl,hr⟩ := hd.zero
  simp only [transverse,Pi.div_apply,Pi.sub_apply,Pi.mul_apply,hl,mul_zero,sub_zero] at hr
  exact ⟨hl,(div_eq_zero_iff.mp hr).resolve_right h.ne⟩

end Adapted

end Triad

end Heat.Helmholtz.Fiber
