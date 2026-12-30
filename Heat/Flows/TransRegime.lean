module

public import Heat.Flows.TransOrthogonal
public import Heat.Flows.SnapshotRegimes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


lemma fibre_direction (h : LineChart B a b A vertical W 0) (hx : x ∈ B)
    {y : Point} (hy : y ∈ fibre a b B x) : ∃ r : ℝ, gram a b y - gram a b x = r • Split.last := by
  obtain ⟨s,hs,_⟩ := h.image _ hx
  obtain ⟨t,ht,_⟩ := h.image _ hy.1
  refine ⟨t-s,?_⟩
  rw [ht,hs,pair_eq_iff.mpr hy.2,sub_smul,vertical]
  abel

theorem ranks (h : LineChart B a b A vertical W 0) (hx : x ∈ B) : TwoRanks a b B x := by
  have hr := h.varies B Subset.rfl h.dom x hx
  have hn : Split.last ≠ 0 := by
    intro he
    exact one_ne_zero (congrFun he 2 : (1 : ℝ) = 0)
  exact ⟨hr,le_antisymm
    (rankOn_le_two (self_mem_fibre hx a b) hn (fun _ hy => fibre_direction h hx hy))
    (hr ▸ arcRank_le_globalRank a b B x)⟩

theorem regime (h : LineChart B a b A vertical W 0) (hu : Snapshot.System B I a b u) :
    Snapshot.Regime.I.holds a b B := by
  apply (hu.singular_iff (h.varies B Subset.rfl h.dom)).mpr
  intro x hx y hy
  obtain ⟨r,hr⟩ := fibre_direction h hx (connectedComponentIn_subset _ _ hy)
  rw [hr,Snapshot.disc_smul]
  simp [Snapshot.disc,Split.last]

end Transnormal
end Heat.Flows
