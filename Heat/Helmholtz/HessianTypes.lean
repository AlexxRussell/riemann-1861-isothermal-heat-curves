module

public import Heat.Helmholtz.HessianStill

@[expose] public section

/-! Intrinsic, mutually exclusive Hessian types on a connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Branch
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Bivariate (step step_analytic step_second normal_steps normal_coord discriminant)
open Fiber (PlaneProfile PlaneAtlas)
open Heat.Helmholtz.Invertible (GraphAt Patch)

variable {p : Point} {a b c : Scalar} {F A : Labels → ℝ} {v w z : Labels}
  {B : Set Point} {μ ν σ : ℝ} {N : Labels → Point} {i : Fin 3}


def HasInverse (B : Set Point) (a b c : Scalar) := ∃ x ∈ B, ∃ F, GraphAt a b c F x

def Rotates (B : Set Point) (a b c : Scalar) := ∃ x ∈ B, Umbilic.MovingAt a b c x

lemma excludes_fixed (ht : Triple B a b c μ ν σ) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3)
    (hi : HasInverse B a b c) : ¬ SingularFixed B a b := by
  intro hs
  obtain ⟨x,hx,F,h⟩ := hi
  obtain ⟨y,hy,hg,i,N,A,hp⟩ := touching ht ho hc hr hx
    (h.near (Reg.eigen_analytic ho ht.first _ hx) (Reg.eigen_analytic ho ht.second _ hx))
  obtain ⟨r,he⟩ := multiple (lift ho hy ht hp hg.1 hg.2.1)
  have hz : discriminant (normal F (pair a b y)) = 0 := by
    rw [he,Bivariate.discriminant_smul,hs.2 _ hy,mul_zero]
  rw [normal_steps hg.1] at hz
  simp only [discriminant,Matrix.cons_val,step_second _ _ hg.1] at hz
  apply hg.2.2
  unfold Null.detH
  linear_combination hz / 4

lemma excludes_rotation (ht : Triple B a b c μ ν σ) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3)
    (hi : HasInverse B a b c) : ¬ Rotates B a b c := by
  obtain ⟨x,hx,F,h⟩ := hi
  obtain ⟨y,hy,hn⟩ := Invertible.graph_nonzero ho hc ht hx hr h
  rintro ⟨z,hz,G,v,w,hf,hg,hm⟩
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hd := Reg.eigen_analytic ho ht.third
  have hq := (Null.ana_pair (ha _ hz) (hb _ hz)).continuousAt
  have hg' : Invertible.curvature a b c =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [ho.eventually_mem hz,hq.eventually hf.eventually_analyticAt,
      eventually_eventually_nhds.mpr hg,hq.eventually hm.singular] with t hb' hf hg hm
    rw [Invertible.curvature_eq (ha _ hb') (hb _ hb') hf hg,hm,mul_zero,zero_smul]
  have hk : AnalyticOnNhd ℝ (Invertible.curvature a b c) B :=
    fun _ ht => Invertible.ana_curvature (ha _ ht) (hb _ ht) (hd _ ht)
  exact hn (hk.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz hg' hy)

lemma fixed_of_remaining (ht : Triple B a b c μ ν σ) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3)
    (hi : ¬ HasInverse B a b c) (hm : ¬ Rotates B a b c) :
    SingularFixed B a b := by
  have gr := (active_rank ht ho hc hr.2.1.1).trans hr.2.2
  obtain ⟨p,hp,_⟩ := hr.2.1.1
  obtain ⟨x,hx,i,N,A,F,hf,hn⟩ :=
    (Fiber.generic_plane ht ho hc gr hr.1.2.2).witness ⟨p,hp⟩
  obtain ⟨j,P,hd,he⟩ := normal_fixed hf ho hx hm (singular hf ho hx hi) hn
  exact global_fixed hf hc hx (Reg.eigen_analytic ho ht.first)
    (Reg.eigen_analytic ho ht.second) hn hd he

end Heat.Helmholtz.Branch
