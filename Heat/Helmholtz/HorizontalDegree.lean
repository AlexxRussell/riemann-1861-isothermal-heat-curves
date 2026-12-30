module

public import Heat.Helmholtz.VerticalProduct

@[expose] public section

/-! A horizontal lift X preserves basic germs. If Xs is cubic in
the vertical coordinate s, applying X raises vertical degree by at
most two, with an explicit leading coefficient. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


structure Horizontal (N X : Field3) (s : Scalar) (p : Point) : Prop where
  n : AnalyticAt ℝ N p
  x : AnalyticAt ℝ X p
  coord : AnalyticAt ℝ s p
  unit : adv N s =ᶠ[𝓝 p] 1
  comm : ∀ᶠ y in 𝓝 p, bracket N X y = adv N (adv X s) y • N y

variable {N X : Field3} {p : Point} {n : ℕ} {f s : Scalar} {a d : ℝ}

namespace Horizontal

lemma near (h : Horizontal N X s p) : ∀ᶠ y in 𝓝 p, Horizontal N X s y := by
  filter_upwards [h.n.eventually_analyticAt,h.x.eventually_analyticAt,
    h.coord.eventually_analyticAt,eventually_eventually_nhds.mpr h.unit,
    eventually_eventually_nhds.mpr h.comm] with y a b c d e
  exact ⟨a,b,c,d,e⟩

lemma grade (h : Horizontal N X s p) : Grade N p 1 s 1 := by
  apply Grade.step h.coord
  exact ((Basic.const N p 1).grade.adjust (by norm_num)).congr h.unit.symm

lemma commute (h : Horizontal N X s p) (hf : AnalyticAt ℝ f p) :
    adv N (adv X f) =ᶠ[𝓝 p] adv X (adv N f) + adv N (adv X s)*adv N f := by
  filter_upwards [h.near,hf.eventually_analyticAt] with y hy he
  have hh := adv_comm hy.n hy.x he
  rw [hy.comm.self_of_nhds,D_vec_smul,smul_eq_mul] at hh
  exact (sub_eq_iff_eq_add'.mp hh)

lemma basic (h : Horizontal N X s p) (hf : Basic N p f) : Basic N p (adv X f) := by
  refine ⟨anaAdv h.x hf.ana,(h.commute hf.ana).trans ?_⟩
  filter_upwards [adv_congr X hf.flat,hf.flat] with y he he'
  have hh : adv X (0:Scalar) y = 0 := D_const _ _ _
  simp [he,he',hh]

lemma raised (h : Horizontal N X s p) (hd : Grade N p 3 (adv X s) d)
    (hf : Grade N p n f a) :
    Grade N p (n+2) (adv X f) (n*d*a) := by
  induction n generalizing f a with
  | zero => simpa only [Nat.cast_zero,zero_mul] using!
      (h.basic hf.basic).grade.pad (show 0 < 2 by decide)
  | succ n ih =>
    apply Grade.step (anaAdv h.x hf.ana)
    have hr := hd.lower.mul hf.lower
    rw [show 2+n = n+2 by omega] at hr
    exact (((ih hf.lower).add hr).adjust (by
      push_cast
      ring)).congr (h.commute hf.ana).symm

end Horizontal

end Heat.Helmholtz.Fiber
