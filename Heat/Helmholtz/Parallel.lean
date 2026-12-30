module

public import Heat.Helmholtz.Flat
public import Heat.Helmholtz.Killing

@[expose] public section

/-! Projectivizing the first-order system gives constant Euclidean motion
parameters. We use a coordinate of the pair which is nonzero near the basepoint. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {A B : Point → Point} {a b : Scalar} {x : Point} {k : Point → Scalar}

def Recurrent (k : Point → Scalar) (A : Point → Point) (x : Point) : Prop :=
  AnalyticAt ℝ A x ∧ ∀ u : Point, D u A x = k u x • A x

lemma recurrent_ratio (hA : ∀ᶠ y in 𝓝 x, Recurrent k A y)
    (hB : ∀ᶠ y in 𝓝 x, Recurrent k B y) {i : Fin 3} (hi : B x i ≠ 0) (j : Fin 3) :
    ∀ᶠ y in 𝓝 x, A y j / B y i = A x j / B x i := by
  have hn := (anaCoord hB.self_of_nhds.1 i).continuousAt.eventually_ne hi
  obtain ⟨U,ho,hc,hx,hh⟩ := neighborhood_ball (hA.and (hB.and hn))
  let F : Scalar := fun y => A y j / B y i
  have hd : DifferentiableOn ℝ F U := fun y hy =>
    (anaDiv (anaCoord (hh y hy).1.1 j) (anaCoord (hh y hy).2.1.1 i)
      (hh y hy).2.2).differentiableAt.differentiableWithinAt
  have hz : EqOn (fderiv ℝ F) 0 U := by
    intro y hy
    obtain ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hi'⟩ := hh y hy
    apply ContinuousLinearMap.ext
    intro u
    change D u (fun z => A z j / B z i) y = 0
    rw [D_div u (anaCoord ha j) (anaCoord hb i) hi', D_coord u ha,D_coord u hb,ha',hb',
      Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨r,hr⟩ := ho.exists_is_const_of_fderiv_eq_zero hc hd hz
  exact (ho.eventually_mem hx).mono fun y hy => (hr y hy).trans (hr x hx).symm

lemma recurrent_pair (hA : ∀ᶠ y in 𝓝 x, Recurrent k A y)
    (hB : ∀ᶠ y in 𝓝 x, Recurrent k B y) (hne : B x ≠ 0) :
    ∀ᶠ y in 𝓝 x, ∃ r : ℝ, r ≠ 0 ∧ A y = r • A x ∧ B y = r • B x := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, B x i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hn := (anaCoord hB.self_of_nhds.1 i).continuousAt.eventually_ne hi
  filter_upwards [hn,eventually_all.mpr (recurrent_ratio hA hB hi),
    eventually_all.mpr (recurrent_ratio hB hB hi)] with y hy ha hb
  have aux {C : Point → Point} (h : ∀ j, C y j / B y i = C x j / B x i) :
      C y = (B y i / B x i) • C x := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,
      (div_eq_div_iff hy hi).mp (h j),mul_comm]
  exact ⟨B y i / B x i,div_ne_zero hy hi,aux ha,aux hb⟩

def intercept (a b : Scalar) (x : Point) := tangent a b x - (angular a b x ⨯₃ x)

lemma BasicPair.intercept_recurrent (h : BasicPair a b x) :
    Recurrent (gauge (tangent a b) (angular a b)) (intercept a b) x := by
  have hi : AnalyticAt ℝ (fun y : Point => y) x := analyticAt_id
  refine ⟨anaSub h.anaT (anaCross h.anaW hi), fun u => ?_⟩
  unfold intercept
  rw [D_sub u h.anaT (anaCross h.anaW hi), D_cross u h.anaW hi, D_id,
    h.tangent_deriv,h.flat,map_smul,LinearMap.smul_apply,smul_sub]
  abel

lemma BasicPair.motion_near (h : BasicPair a b x) :
    ∃ d w : Point, (d ≠ 0 ∨ w ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, ∃ r : ℝ, r ≠ 0 ∧ tangent a b y = r • motion d w y := by
  let d := intercept a b
  let w := angular a b
  let k := gauge (tangent a b) w
  have hd : ∀ᶠ y in 𝓝 x, Recurrent k d y := h.near.mono fun _ hy => hy.intercept_recurrent
  have hw : ∀ᶠ y in 𝓝 x, Recurrent k w y := h.near.mono fun _ hy => ⟨hy.anaW,hy.flat⟩
  have hn : d x ≠ 0 ∨ w x ≠ 0 := by
    by_contra! h₀
    have h₁ : tangent a b x = d x + (w x ⨯₃ x) := (sub_add_cancel _ _).symm
    rw [h₀.1,h₀.2,map_zero,LinearMap.zero_apply,zero_add] at h₁
    exact h.reg h₁
  have hp : ∀ᶠ y in 𝓝 x, ∃ r : ℝ, r ≠ 0 ∧ d y = r • d x ∧ w y = r • w x := by
    rcases hn with hn|hn
    · filter_upwards [recurrent_pair hw hd hn] with y hy
      obtain ⟨r,hr,he,he'⟩ := hy
      exact ⟨r,hr,he',he⟩
    exact recurrent_pair hd hw hn
  refine ⟨d x,w x,hn,?_⟩
  filter_upwards [hp] with y hy
  obtain ⟨r,hr,he,he'⟩ := hy
  refine ⟨r,hr,?_⟩
  have ht : tangent a b y = d y + (w y ⨯₃ y) := (sub_add_cancel _ _).symm
  rw [ht,he,he',map_smul,LinearMap.smul_apply,motion,smul_add]

end Heat.Helmholtz
