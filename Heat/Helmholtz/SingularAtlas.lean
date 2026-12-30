module

public import Heat.Helmholtz.SingularStamp

@[expose] public section

/-! Every rank-two pair is covered generically by ordinary patches with stable symbol tests. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

open Recovery (Cover ChartType)

variable {p : Point} {μ ν σ κ r s : ℝ} {a b c d e f : Scalar} {B : Set Point}
  {k : ChartType} {X Y : Model p} {M : Law}

lemma near (H : Recovery.Patch M a b c σ p) :
    ∀ᶠ y in 𝓝 p, Locus a b H.C H.D y ∧
      ∀ h : Locus a b H.C H.D y, ∃ K : Recovery.Patch M a b c σ y,
        K.model = Recovery.chart h := by
  have hp := H.ordinary.submersion.pair_cont
  filter_upwards [H.ordinary.near,hp.eventually H.analytic.eventually_analyticAt,
    eventually_eventually_nhds.mpr H.formula,hp.eventually
      (eventually_eventually_nhds.mpr H.equation)] with y ho hf h₀ he
  exact ⟨ho.toNormalizedLine,fun _ => ⟨⟨H.C,H.D,H.F,ho,hf,h₀,he⟩,rfl⟩⟩

def Meets (Q : ∀ {p : Point}, Model p → Prop) (a b c : Scalar) (μ ν σ : ℝ) (p : Point) :=
  ∃ k, ∃ H : Cover k a b c μ ν σ p, Q H.model

theorem atlas_of_ground (Q : ∀ {p : Point}, Model p → Prop)
    (hg : ∀ a b C E, Ground (Locus a b C E) (fun _ h => Q (Recovery.chart h)))
    (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : pairRank B a b = 2) : Generic B (Meets Q a b c μ ν σ) := by
  obtain ⟨U,hu,hs,hd,hh⟩ := Recovery.atlas ht ho hc hr
  let V := {x | x ∈ B ∧ Meets Q a b c μ ν σ x}
  refine ⟨interior V,isOpen_interior,fun _ hx => (interior_subset hx).1,?_,
    fun _ hx => (interior_subset hx).2⟩
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro W hw hxw
  obtain ⟨y,hyw,hy⟩ := _root_.mem_closure_iff.mp (hd hx) W hw hxw
  obtain ⟨k,⟨H⟩⟩ := hh y hy
  obtain ⟨S,hS,hoS,hyS⟩ := mem_nhds_iff.mp (((hw.inter hu).eventually_mem
    (show y ∈ W ∩ U from ⟨hyw,hy⟩)).and (near H))
  obtain ⟨T,hoT,⟨z,hz⟩,hT,ht⟩ := hg _ _ H.C H.D S hoS ⟨y,hyS⟩
    (fun _ h => (hS h).2.1)
  refine ⟨z,(hS (hT hz)).1.1,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hoT.mem_nhds hz) ?_)⟩
  intro u hu
  obtain ⟨hu',hu'',he⟩ := hS (hT hu)
  obtain ⟨K,hK⟩ := he hu''
  exact ⟨hs hu'.2,k,K,by rw [hK]; exact ht u hu hu''⟩

abbrev HasSeed := Meets (@Ordinary)

theorem atlas (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : pairRank B a b = 2) : Generic B (HasSeed a b c μ ν σ) :=
  atlas_of_ground (@Ordinary) (fun a b C E => (smooth a b C E).ordinary) ho hc ht hr

end Heat.Helmholtz.Singular
