module

public import Heat.Flows.ParabolicClassify

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving.Spatial.Parabolic
open Heat.Helmholtz Transnormal Quadratic

/-- Intrinsic uniqueness of the rank-one null direction across any two
overlapping orthogonal vertical `LineChart`s sharing the same local
fibre arcs (`subsec:m2-rank1`, `prop:rank1-d0`): at every point of
`B₁ ∩ B₂`, `gradient r₁ y` and `gradient r₂ y` are nonzero and
parallel, so the line subbundle `N_y = span{∇r(y)}` is independent of
the local chart construction. -/
theorem null_direction_unique {B₁ B₂ : Set Point} {r₁ s₁ r₂ s₂ : Scalar}
    {A₁ A₂ : Labels → Point} {W₁ V₁ W₂ V₂ : Labels → Labels}
    (h₁ : LineChart B₁ r₁ s₁ A₁ vertical W₁ V₁)
    (h₂ : LineChart B₂ r₂ s₂ A₂ vertical W₂ V₂)
    (_ho₁ : ∀ y ∈ B₁, gradient r₁ y ⬝ᵥ gradient s₁ y = 0)
    (ho₂ : ∀ y ∈ B₂, gradient r₂ y ⬝ᵥ gradient s₂ y = 0)
    (hsame : TranslationODE.Same (B₁ ∩ B₂) r₁ s₁ r₂ s₂)
    {y : Point} (hy₁ : y ∈ B₁) (hy₂ : y ∈ B₂) :
    gradient r₁ y ≠ 0 ∧ gradient r₂ y ≠ 0 ∧
      gradient r₁ y ⨯₃ gradient r₂ y = 0 := by
  have hr1_ne : gradient r₁ y ≠ 0 := fun hz => h₁.reg y hy₁ (by simp [hz])
  have hr2_ne : gradient r₂ y ≠ 0 := fun hz => h₂.reg y hy₂ (by simp [hz])
  have hs2_ne : gradient s₂ y ≠ 0 := fun hz => h₂.reg y hy₂ (by simp [hz])
  refine ⟨hr1_ne,hr2_ne,?_⟩
  let U := B₁ ∩ B₂
  have hUo : IsOpen U := h₁.dom.inter h₂.dom
  have hyU : y ∈ U := ⟨hy₁,hy₂⟩
  have hch₂ : Snapshot.Chart U r₂ s₂ :=
    ⟨hUo,fun z hz => (h₂.first z hz.2).contDiffAt,
      fun z hz => (h₂.second z hz.2).contDiffAt,fun z hz => h₂.reg z hz.2⟩
  have hb_r1 : basicOnArcs r₂ s₂ U r₁ := by
    intro p hp z hz w hw
    exact ((hsame.pair (on_arc hz).1 (on_arc hw).1).mpr
      (pair_eq_iff.mpr ⟨(on_arc hz).2.1.trans (on_arc hw).2.1.symm,
        (on_arc hz).2.2.trans (on_arc hw).2.2.symm⟩) |> pair_eq_iff.mp).1
  obtain ⟨c₁,c₂,hc⟩ := hch₂.gradient_arc
    (fun z hz => (h₁.first z hz.1).contDiffAt) hb_r1 hyU
  have hnorm_const : ∀ z ∈ arc r₂ s₂ U y,
      gradient r₁ z ⬝ᵥ gradient r₁ z = gradient r₁ y ⬝ᵥ gradient r₁ y := by
    intro z hz
    have hz1 : z ∈ B₁ := (on_arc hz).1.1
    have hpair1 : pair r₁ s₁ z = pair r₁ s₁ y :=
      (hsame.pair (on_arc hz).1 hyU).mpr (pair_eq_iff.mpr (on_arc hz).2)
    obtain ⟨t₁,hg₁,_⟩ := h₁.image z hz1
    obtain ⟨t₂,hg₂,_⟩ := h₁.image y hy₁
    have e1 := congrFun hg₁ 0
    have e2 := congrFun hg₂ 0
    simp only [gram,vertical,Split.last,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,mul_zero,add_zero,hpair1] at e1 e2
    exact e1.trans e2.symm
  have hrr_eq : ∀ z ∈ arc r₂ s₂ U y,
      c₁ ^ 2 * (A₂ (pair r₂ s₂ y) 0) +
        c₂ ^ 2 * (gradient s₂ z ⬝ᵥ gradient s₂ z) =
      c₁ ^ 2 * (A₂ (pair r₂ s₂ y) 0) +
        c₂ ^ 2 * (gradient s₂ y ⬝ᵥ gradient s₂ y) := by
    intro z hz
    have hz2 : z ∈ B₂ := (on_arc hz).1.2
    have hpair2 : pair r₂ s₂ z = pair r₂ s₂ y := pair_eq_iff.mpr (on_arc hz).2
    obtain ⟨_,hgz,_⟩ := h₂.image z hz2
    obtain ⟨_,hgy,_⟩ := h₂.image y hy₂
    have hA_z : gradient r₂ z ⬝ᵥ gradient r₂ z = A₂ (pair r₂ s₂ y) 0 := by
      simpa [gram,vertical,Split.last,hpair2] using congrFun hgz 0
    have hA_y : gradient r₂ y ⬝ᵥ gradient r₂ y = A₂ (pair r₂ s₂ y) 0 := by
      simpa [gram,vertical,Split.last] using congrFun hgy 0
    have hc_eq := hnorm_const z hz
    rw [hc z hz,hc y (mem_arc r₂ s₂ hyU),
      add_dotProduct,dotProduct_add,dotProduct_add,
      add_dotProduct,dotProduct_add,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      ho₂ z hz2,ho₂ y hy₂,
      dotProduct_comm (gradient s₂ z) (gradient r₂ z),ho₂ z hz2,
      dotProduct_comm (gradient s₂ y) (gradient r₂ y),ho₂ y hy₂,
      hA_z,hA_y] at hc_eq
    simp only [smul_eq_mul] at hc_eq
    linarith
  have hvar := h₂.varies U inter_subset_right hUo y hyU
  obtain ⟨z,hz,hne⟩ := ((Snapshot.rank_two_test (mem_arc r₂ s₂ hyU)).mp hvar).1
  have hss_ne : gradient s₂ z ⬝ᵥ gradient s₂ z ≠ gradient s₂ y ⬝ᵥ gradient s₂ y := by
    intro heq
    have hz2 : z ∈ B₂ := (on_arc hz).1.2
    have hpair2 : pair r₂ s₂ z = pair r₂ s₂ y := pair_eq_iff.mpr (on_arc hz).2
    obtain ⟨_,hgz,_⟩ := h₂.image z hz2
    obtain ⟨_,hgy,_⟩ := h₂.image y hy₂
    apply hne
    funext i; fin_cases i
    · have e1 := congrFun hgz 0; have e2 := congrFun hgy 0
      simp only [gram,vertical,Split.last,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Matrix.cons_val_zero,mul_zero,add_zero,hpair2] at e1 e2
      exact e1.trans e2.symm
    · exact (ho₂ z hz2).trans (ho₂ y hy₂).symm
    · exact heq
  have hc2_zero : c₂ = 0 := by
    have hmul : c₂ ^ 2 * (gradient s₂ z ⬝ᵥ gradient s₂ z -
        gradient s₂ y ⬝ᵥ gradient s₂ y) = 0 := by linarith [hrr_eq z hz]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hss_ne))
  have hgr := hc y (mem_arc r₂ s₂ hyU)
  rw [hc2_zero,zero_smul,add_zero] at hgr
  rw [hgr,map_smul,LinearMap.smul_apply,cross_self,smul_zero]

/-- On any Regime I rank-one system on `B`, every point `p ∈ B` carries
a local analytic orthogonal vertical `LineChart` with `V 0 = 0`, and
any two such local charts agree in their unit null direction `span{∇r}`
everywhere on their overlap (`prop:rank1-d0` global line subbundle). -/
theorem global_null_bundle {B : Set Point} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}
    (hsys : Snapshot.System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ x ∈ B, arcRank a b B x = 2) (hreg1 : Snapshot.Regime.I.holds a b B) :
    (∀ p ∈ B, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
      0 < δ ∧ ball p δ ⊆ B ∧
      LineChart (ball p δ) r s A' vertical W' V' ∧
      (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
      (∀ y ∈ ball p δ, V' (pair r s y) 0 = 0) ∧
      (Vertical.Models p δ r s ∨ TranslationODE.Models (ball p δ) r s)) := by
  intro p hp
  obtain ⟨δ,r,s,A',W',V',hδ,hsub,hline,horth,hnd,_,hmod,_⟩ :=
    parabolic_local_classification hsys hi hm hreg1 hp
  exact ⟨δ,r,s,A',W',V',hδ,hsub,hline,horth,hnd,hmod⟩

end Moving.Spatial.Parabolic
end Heat.Flows