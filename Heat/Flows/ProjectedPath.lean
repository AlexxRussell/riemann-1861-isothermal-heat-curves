module

public import Mathlib.Topology.Subpath
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Surjections admitting local sections need not lift paths
globally. It suffices to lift a subdivision and connect successive
lifts by paths projecting to null loops. -/

namespace ProjectedPath
open scoped unitInterval
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : C(X,Y)} {a b c : Y}

def Bridges (q : C(X,Y)) :=
  ∀ (a : Y) (x y : X) (hx : a = q x) (hy : a = q y), ∃ γ : Path x y,
    ((γ.map q.continuous).cast hx hy).Homotopic (Path.refl a)

def Lifts (q : C(X,Y)) {a b : Y} (p : Path a b) :=
  ∃ (x y : X) (hx : a = q x) (hy : b = q y) (γ : Path x y),
    ((γ.map q.continuous).cast hx hy).Homotopic p

lemma Lifts.cast {a' b' : Y} {p : Path a b} (h : Lifts q p)
    (ha : a' = a) (hb : b' = b) : Lifts q (p.cast ha hb) := by
  subst a' b'
  exact h

lemma Lifts.trans (hq : Bridges q) {p : Path a b} {r : Path b c}
    (h : Lifts q p) (h' : Lifts q r) : Lifts q (p.trans r) := by
  obtain ⟨x,y,hx,hy,α₁,hα₁⟩ := h
  obtain ⟨z,w,hz,hw,α₂,hα₂⟩ := h'
  obtain ⟨γ,hγ⟩ := hq b y z hy hz
  refine ⟨x,w,hx,hw,(α₁.trans γ).trans α₂,?_⟩
  rw [Path.map_trans,Path.map_trans]
  exact ((hα₁.hcomp hγ).trans (Path.Homotopic.trans_refl p)).hcomp hα₂

lemma Lifts.homotopic {p r : Path a b} (h : Lifts q p) (hp : p.Homotopic r) : Lifts q r := by
  obtain ⟨x,y,hx,hy,γ,hγ⟩ := h
  exact ⟨x,y,hx,hy,γ,hγ.trans hp⟩

def LocallyLifts (q : C(X,Y)) :=
  ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
    ∀ {a b : Y} (p : Path a b), range p ⊆ U → Lifts q p

lemma all_lift (hq : Bridges q) (hl : LocallyLifts q) (p : Path a b) : Lifts q p := by
  choose U ho hu h using hl
  have hc : (univ : Set I) ⊆ ⋃ (y : Y), p ⁻¹' U y :=
    fun t _ => mem_iUnion.mpr ⟨p t,hu (p t)⟩
  obtain ⟨t,hz,hm,⟨n,hn⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun y => (ho y).preimage p.continuous) hc
  have k (m : ℕ) : Lifts q (p.subpath 0 (t m)) := by
    induction m with
    | zero =>
      rw [hz,Path.subpath_self]
      apply h (p 0)
      rintro _ ⟨s,rfl⟩
      exact hu _
    | succ m ih =>
      obtain ⟨y,hy⟩ := hsub m
      have hs : Lifts q (p.subpath (t m) (t (m+1))) := by
        apply h y
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ m))]
        rintro _ ⟨s,hs,rfl⟩
        exact hy hs
      exact (ih.trans hq hs).homotopic (.subpath_trans_subpath _ _ _ _)
  have h₁ := k n
  rw [hn n le_rfl,Path.subpath_zero_one] at h₁
  exact h₁.cast p.source.symm p.target.symm

theorem simply_connected [SimplyConnectedSpace X] [PathConnectedSpace Y]
    (hq : Bridges q) (hl : LocallyLifts q) : SimplyConnectedSpace Y := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun a p => ?_⟩
  obtain ⟨x,y,hx,hy,γ,hγ⟩ := all_lift hq hl p
  obtain ⟨α₁,hα₁⟩ := hq a x y hx hy
  have he := (simply_connected_iff_paths_homotopic'.mp
    (inferInstance : SimplyConnectedSpace X)).2 γ α₁
  exact hγ.symm.trans (((he.map q).pathCast hx hy).trans hα₁)

end ProjectedPath

end Heat.Flows
