module

public import Heat.Helmholtz.Calculus

@[expose] public section

/-! Calculus for basic scalar germs. They are exactly the analytic
germs constant under a specified vertical field. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


abbrev Field3 := Point → Point

variable {N X Y : Field3} {p : Point} {f g : Scalar}

def bracket (X Y : Field3) := adv X Y - adv Y X

lemma adv_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Point → E} (N : Field3) (h : f =ᶠ[𝓝 p] g) : adv N f =ᶠ[𝓝 p] adv N g :=
  (eventually_eventually_nhds.mpr h).mono fun _ he => D_congr _ he

lemma adv_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Point → E} (hX : AnalyticAt ℝ X p) (hY : AnalyticAt ℝ Y p) (h : AnalyticAt ℝ f p) :
    adv X (adv Y f) p - adv Y (adv X f) p = D (bracket X Y p) f p := by
  change D (X p) (adv Y f) p - D (Y p) (adv X f) p =
    D (D (X p) Y p - D (Y p) X p) f p
  rw [D_adv_comm _ hY h,D_adv_comm _ hX h,D_comm _ _ h]
  unfold D
  rw [map_sub]
  abel

lemma adv_add (N : Field3) (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    adv N (f + g) =ᶠ[𝓝 p] adv N f + adv N g := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y h k
  exact D_add _ h k

lemma adv_sub (N : Field3) (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    adv N (f - g) =ᶠ[𝓝 p] adv N f - adv N g := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y h k
  exact D_sub _ h k

lemma adv_mul (N : Field3) (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    adv N (f * g) =ᶠ[𝓝 p] adv N f * g + f * adv N g := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y h k
  exact D_mul _ h k

structure Basic (N : Field3) (p : Point) (f : Scalar) : Prop where
  ana : AnalyticAt ℝ f p
  flat : adv N f =ᶠ[𝓝 p] 0

namespace Basic

lemma near (h : Basic N p f) : ∀ᶠ x in 𝓝 p, Basic N x f :=
  (h.ana.eventually_analyticAt.and (eventually_eventually_nhds.mpr h.flat)).mono
    fun _ e => ⟨e.1,e.2⟩

lemma zero (h : Basic N p f) : adv N f p = 0 := h.flat.eq_of_nhds

lemma const (N : Field3) (p : Point) (c : ℝ) : Basic N p (fun _ => c) :=
  ⟨analyticAt_const,Eventually.of_forall fun _ => D_const _ _ _⟩

lemma congr (h : Basic N p f) (he : f =ᶠ[𝓝 p] g) : Basic N p g :=
  ⟨h.ana.congr he,(adv_congr N he).symm.trans h.flat⟩

lemma add (h : Basic N p f) (k : Basic N p g) : Basic N p (f + g) := by
  refine ⟨h.ana.add k.ana,(adv_add N h.ana k.ana).trans ?_⟩
  filter_upwards [h.flat,k.flat] with x hx hy
  simp [hx,hy]

lemma sub (h : Basic N p f) (k : Basic N p g) : Basic N p (f - g) := by
  refine ⟨h.ana.sub k.ana,(adv_sub N h.ana k.ana).trans ?_⟩
  filter_upwards [h.flat,k.flat] with x hx hy
  simp [hx,hy]

lemma mul (h : Basic N p f) (k : Basic N p g) : Basic N p (f * g) := by
  refine ⟨h.ana.mul k.ana,(adv_mul N h.ana k.ana).trans ?_⟩
  filter_upwards [h.flat,k.flat] with x hx hy
  simp [hx,hy]

lemma div (h : Basic N p f) (k : Basic N p g) (hn : g p ≠ 0) :
    Basic N p (f / g) := by
  refine ⟨h.ana.div k.ana hn,?_⟩
  filter_upwards [h.near,k.near,k.ana.continuousAt.eventually_ne hn] with y h' k' hn'
  change D (N y) (fun x => f x/g x) y = 0
  have hf : D (N y) f y = 0 := h'.zero
  have hg : D (N y) g y = 0 := k'.zero
  rw [D_div _ h'.ana k'.ana hn',hf,hg]
  simp

end Basic

end Heat.Helmholtz.Fiber
