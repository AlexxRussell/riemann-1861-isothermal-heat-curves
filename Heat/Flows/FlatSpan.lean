module

public import Heat.Flows.FlatWave
public import Heat.Flows.FieldDimension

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

open FiniteHeat Snapshot Heat.Helmholtz
variable {B U : Set Point} {a b l m : Scalar} {x : Point} {E : Point → Point → Prop}
    {I : Set ℝ} {t s : ℝ} {M N : Law}


lemma wave_heat (ho : IsOpen B) (hl : EigenOn B l 0) (hm : EigenOn B m 1) :
    ClassicalOn B univ (wave l m) := by
  have ha := Reg.eigen_analytic ho hl
  have hb := Reg.eigen_analytic ho hm
  have hc : CaloricOn B univ (wave l m) := by
    intro t _ y hy
    refine ⟨(ha _ hy).contDiffAt.add (contDiffAt_const.mul (hb _ hy).contDiffAt),?_⟩
    rw [wave_lap ho hl hm hy]
    exact ((Real.hasDerivAt_exp t).mul_const (m y)).const_add (l y)
  apply hc.classical ho isOpen_univ
  intro t _ y hy
  exact ((ha _ hy).contDiffAt.comp (t,y) contDiffAt_snd).add
    (contDiffAt_fst.exp.mul ((hb _ hy).contDiffAt.comp (t,y) contDiffAt_snd))

lemma wave_basic (hl : descends B E l) (hm : descends B E m) (s : ℝ) :
    descends B E (wave l m s) := by
  intro y hy z hz he
  rw [wave,wave,hl y hy z hz he,hm y hy z hz he]

theorem wave_spans (hl : AnalyticAt ℝ l x) (hm : AnalyticAt ℝ m x)
    (hr : regular l m x) (hi : IsOpen I) (hn : I.Nonempty) : Spanning (wave l m) I x := by
  obtain ⟨s,hs⟩ := hn
  obtain ⟨u,v,hu,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hi.mem_nhds hs)
  obtain ⟨t,ht,ht'⟩ := exists_between hu.2
  have htI := hv (show t ∈ Ioo u v from ⟨hu.1.trans ht,ht'⟩)
  have hst : regular (wave l m s) (wave l m t) x :=
    (regular_transform (wave_grad hl hm s) (wave_grad hl hm t)).mpr
      ⟨by simpa only [one_mul,mul_one] using sub_ne_zero.mpr (Real.exp_lt_exp.mpr ht).ne',hr⟩
  let Z := Submodule.span ℝ ((fun t => gradient (wave l m t) x) '' I)
  have h₁ : Z ≤ Submodule.span ℝ {gradient l x,gradient m x} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,_,rfl⟩
    exact Submodule.mem_span_pair.mpr ⟨_,_,(wave_grad hl hm r).symm⟩
  have h₂ : Submodule.span ℝ {gradient (wave l m s) x,gradient (wave l m t) x} ≤ Z :=
    Submodule.span_mono (insert_subset ⟨s,hs,rfl⟩ (singleton_subset_iff.mpr ⟨t,htI,rfl⟩))
  exact le_antisymm ((Submodule.finrank_mono h₁).trans_eq (rank_of_regular hr))
    ((rank_of_regular hst).symm.trans_le (Submodule.finrank_mono h₂))

end Flat
end Reduced
end Heat.Flows
