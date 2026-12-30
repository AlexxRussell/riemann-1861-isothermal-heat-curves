module

public import Heat.Helmholtz.Continuation
public import Heat.Flows.Relations
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-! Pointwise rank two, rotation of the three modes and local factorization. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b c : Scalar} {B U : Set Point} {p : Point} {μ₁ μ₂ μ₃ : ℝ}

lemma coefficients (h : planeRank a b c p) (hr : regular a b p) :
    ∃ r s : ℝ, gradient c p = r • gradient a p + s • gradient b p := by
  have hs : Submodule.span ℝ {gradient a p,gradient b p} =
      Submodule.span ℝ {gradient a p,gradient b p,gradient c p} := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      intro y hy
      simp at hy ⊢
      exact hy.imp_right Or.inl
    rw [rank_of_regular hr]
    exact le_of_eq h
  have hm : gradient c p ∈ Submodule.span ℝ {gradient a p,gradient b p} := by
    rw [hs]
    exact Submodule.subset_span (by simp)
  obtain ⟨r,s,he⟩ := Submodule.mem_span_pair.mp hm
  exact ⟨r,s,he.symm⟩

lemma regular_of_dependence (h : planeRank a b c p) {r s : ℝ}
    (he : gradient c p = r • gradient a p + s • gradient b p) : regular a b p := by
  have hm : gradient c p ∈ Submodule.span ℝ {gradient a p,gradient b p} :=
    Submodule.mem_span_pair.mpr ⟨r,s,he.symm⟩
  unfold planeRank at h
  rw [Set.pair_comm (gradient b p), Set.insert_comm, Submodule.span_insert_eq_span hm] at h
  apply crossProduct_ne_zero_iff_linearIndependent.mpr
  rw [linearIndependent_iff_card_eq_finrank_span, Matrix.range_cons_cons_empty,
    Fintype.card_fin, Set.finrank, h]

lemma unique_coefficients (hr : regular a b p) {r s u v : ℝ}
    (h : r • gradient a p + s • gradient b p = u • gradient a p + v • gradient b p) :
    r = u ∧ s = v := by
  have he : (r-u) • gradient a p + (s-v) • gradient b p = 0 := by
    rw [sub_smul,sub_smul, sub_add_sub_comm, h, sub_self]
  obtain ⟨h₁,h₂⟩ := LinearIndependent.pair_iff.mp
    (crossProduct_ne_zero_iff_linearIndependent.mp hr) (r-u) (s-v) he
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩

lemma Z_third (hc : AnalyticAt ℝ c p)
    (h : planeRank a b c p) (hr : regular a b p) : Z a b c p = 0 := by
  obtain ⟨r,s,he⟩ := coefficients h hr
  rw [Z_scalar a b hc.differentiableAt, he, tangent, add_dotProduct, smul_dotProduct,
    smul_dotProduct, dot_self_cross, dot_cross_self, smul_zero, smul_zero, zero_add]

lemma one_regular (h : planeRank a b c p) :
    regular a b p ∨ regular b c p ∨ regular c a p := by
  by_contra! hn
  rcases hn with ⟨hab,hbc,hca⟩
  unfold regular at hab hbc hca
  push Not at hab hbc hca
  by_cases ha : gradient a p = 0
  · exact (show regular b c p from (by
      have hh : planeRank b c a p := by
        unfold planeRank at *
        rw [Set.insert_comm (gradient a p), Set.pair_comm (gradient a p)] at h
        exact h
      exact regular_of_dependence hh (r := 0) (s := 0) (by simp [ha]))) hbc
  obtain ⟨r,hr⟩ := parallel hab ha
  have hh : planeRank a c b p := by
    unfold planeRank at *
    rw [Set.pair_comm (gradient b p)] at h
    exact h
  have h' := regular_of_dependence hh (r := r) (s := 0) (by simpa)
  exact h' (by rw [← cross_anticomm, hca, neg_zero])

lemma swapTriple (h : Triple B a b c μ₁ μ₂ μ₃) : Triple B b a c μ₂ μ₁ μ₃ :=
  ⟨⟨h.distinct.1.symm,h.distinct.2.2,h.distinct.2.1⟩,h.second,h.first,h.third,
    fun x hx => by
      unfold planeRank
      rw [Set.insert_comm]
      exact h.rank x hx⟩

lemma rotateTriple (h : Triple B a b c μ₁ μ₂ μ₃) : Triple B b c a μ₂ μ₃ μ₁ :=
  ⟨⟨h.distinct.2.2,h.distinct.1.symm,h.distinct.2.1.symm⟩,h.second,h.third,h.first,
    fun x hx => by
      unfold planeRank
      rw [Set.pair_comm (gradient c x),Set.insert_comm]
      exact h.rank x hx⟩

lemma restrictTriple (h : Triple B a b c μ₁ μ₂ μ₃) (hu : U ⊆ B) :
    Triple U a b c μ₁ μ₂ μ₃ :=
  ⟨h.distinct,⟨h.first.1.mono hu,fun x hx => h.first.2 x (hu hx)⟩,
    ⟨h.second.1.mono hu,fun x hx => h.second.2 x (hu hx)⟩,
    ⟨h.third.1.mono hu,fun x hx => h.third.2 x (hu hx)⟩,fun x hx => h.rank x (hu hx)⟩

theorem third_basic (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hr : ∀ x ∈ B, regular a b x) : basicOnArcs a b B c := by
  have hc := Reg.eigen_analytic ho h.third
  intro p hp x hx y hy
  have H : RegularArc a b B p :=
    ⟨ho,hp,Reg.eigen_analytic ho h.first,Reg.eigen_analytic ho h.second,
      fun z hz => hr z (on_arc hz).1⟩
  have he := H.constant (f := c) (fun z hz => hc z (on_arc hz).1)
    (fun z hz => Z_third (hc z (on_arc hz).1) (h.rank z (on_arc hz).1) (H.reg z hz))
  exact (he x hx).trans (he y hy).symm

theorem third_profile (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hp : p ∈ B) (hr : regular a b p) :
    ∃ F : Labels → ℝ, ContDiffAt ℝ 2 F (pair a b p) ∧ c =ᶠ[𝓝 p] F ∘ pair a b := by
  have ha := Reg.eigen_analytic ho h.first p hp
  have hb := Reg.eigen_analytic ho h.second p hp
  have hc := Reg.eigen_analytic ho h.third p hp
  have hn : ∀ᶠ x in 𝓝 p, regular a b x :=
    (anaTangent ha hb).continuousAt.eventually_ne hr
  obtain ⟨U,hu,_,hp',hh⟩ := neighborhood_ball ((ho.eventually_mem hp).and hn)
  exact local_profile hu hp' ha.contDiffAt hb.contDiffAt hr hc.contDiffAt
    (third_basic (restrictTriple h (fun x hx => (hh x hx).1)) hu (fun x hx => (hh x hx).2))

end Heat.Helmholtz
