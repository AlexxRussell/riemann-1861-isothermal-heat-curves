module

public import Heat.Flows.HeatSpacetime
public import Heat.Flows.AnalyticProfile
public import Heat.Flows.Models
public import Heat.Flows.BivariateHessian
public import Heat.Flows.Isotropic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {I : Set ℝ} {U : Set V} {S : Set W}
    {F G : ℝ → V → ℝ} {t : ℝ} {z : V}


/-- Space is analytic and the dependence on all variables together
is smooth. Time analyticity is not assumed. -/
structure Good {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : Set V) (I : Set ℝ) (F : ℝ → V → ℝ) : Prop where
  spatial : ∀ t ∈ I, AnalyticOnNhd ℝ (F t) U
  joint : ∀ t ∈ I, ∀ z ∈ U, ContDiffAt ℝ ∞ (Function.uncurry F) (t,z)

namespace Good

lemma sub (hf : Good U I F) (hg : Good U I G) :
    Good U I (fun t z => F t z - G t z) :=
  ⟨fun _ ht _ hz => (hf.spatial _ ht _ hz).sub (hg.spatial _ ht _ hz),
    fun _ ht _ hz => (hf.joint _ ht _ hz).sub (hg.joint _ ht _ hz)⟩

lemma add (hf : Good U I F) (hg : Good U I G) :
    Good U I (fun t z => F t z + G t z) :=
  ⟨fun _ ht _ hz => (hf.spatial _ ht _ hz).add (hg.spatial _ ht _ hz),
    fun _ ht _ hz => (hf.joint _ ht _ hz).add (hg.joint _ ht _ hz)⟩

lemma mul (hf : Good U I F) (hg : Good U I G) :
    Good U I (fun t z => F t z * G t z) :=
  ⟨fun _ ht _ hz => (hf.spatial _ ht _ hz).mul (hg.spatial _ ht _ hz),
    fun _ ht _ hz => (hf.joint _ ht _ hz).mul (hg.joint _ ht _ hz)⟩

lemma static {g : V → ℝ} (hg : AnalyticOnNhd ℝ g U) :
    Good U I (fun _ => g) :=
  ⟨fun _ _ => hg,fun t _ _ hz => (hg _ hz).contDiffAt.comp (t,_) contDiffAt_snd⟩

lemma temporal {g : ℝ → ℝ} (hg : ∀ t ∈ I, ContDiffAt ℝ ∞ g t) :
    Good U I (fun t _ => g t) :=
  ⟨fun _ _ _ _ => analyticAt_const,fun _ ht z _ => (hg _ ht).comp (_,z) contDiffAt_fst⟩

lemma comp [CompleteSpace V] (hf : Good U I F) {g : W → V} (hg : AnalyticOnNhd ℝ g S) (hm : MapsTo g S U) :
    Good S I (fun t z => F t (g z)) := by
  refine ⟨fun _ ht _ hz => (hf.spatial _ ht _ (hm hz)).comp (hg _ hz),?_⟩
  intro t ht z hz
  have hc : ContDiffAt ℝ ∞ (fun l : ℝ × W => (l.1,g l.2)) (t,z) :=
    contDiffAt_fst.prodMk ((hg z hz).contDiffAt.comp (t,z) contDiffAt_snd)
  exact (hf.joint t ht _ (hm hz)).comp (t,z) hc

lemma time (hf : Good U I F) (ht : t ∈ I) (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (fun s => F s z) t :=
  (hf.joint t ht z hz).comp t (contDiffAt_id.prodMk contDiffAt_const)

lemma congr (hf : Good U I F) (ho : IsOpen U) (hi : IsOpen I)
    (he : ∀ t ∈ I, EqOn (F t) (G t) U) : Good U I G := by
  refine ⟨fun _ ht _ hz => (hf.spatial _ ht _ hz).congr
    ((he _ ht).eventuallyEq_of_mem (ho.mem_nhds hz)),?_⟩
  intro t ht z hz
  apply (hf.joint t ht z hz).congr_of_eventuallyEq
  filter_upwards [(hi.prod ho).mem_nhds (show (t,z) ∈ I ×ˢ U from ⟨ht,hz⟩)] with p hp
  exact (he _ hp.1 hp.2).symm

end Good

end Split
end Heat.Flows
