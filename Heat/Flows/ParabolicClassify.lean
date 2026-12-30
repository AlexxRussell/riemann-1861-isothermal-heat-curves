module

public import Heat.Flows.ParabolicChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving.Spatial.Parabolic
open Heat.Helmholtz Transnormal Quadratic TranslationODE

/-- Intrinsic local parabolic rank-one reduction and classification:
from any regular `C²` spanning system on `B` in Regime I with `arcRank = 2`
everywhere (no assumed `LineChart`), around every point `p ∈ B` there is a
subball admitting a real-analytic orthogonal vertical `LineChart` with
vanishing radial drift `V 0 = 0`, global normal-form membership in one of
the four transnormal or two translation families (`T3`/`T4`), and
automatic agreement of every classical arc solution on full fibres. -/
theorem parabolic_local_classification {B : Set Point} {I : Set ℝ} {a b : Scalar}
    {p : Point} {u : ℝ → Scalar}
    (hsys : Snapshot.System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ x ∈ B, arcRank a b B x = 2)
    (hreg1 : Snapshot.Regime.I.holds a b B) (hp : p ∈ B) :
    ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
      0 < δ ∧ ball p δ ⊆ B ∧
      LineChart (ball p δ) r s A' vertical W' V' ∧
      (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
      (∀ y ∈ ball p δ, V' (pair r s y) 0 = 0) ∧
      Snapshot.System (ball p δ) I r s u ∧
      (Vertical.Models p δ r s ∨ TranslationODE.Models (ball p δ) r s) ∧
      ∀ (J : Set ℝ) (v : ℝ → Scalar), IsOpen J → ClassicalOn (ball p δ) J v →
        ((∀ t ∈ J, basicOnArcs r s (ball p δ) (v t)) ↔
          ∀ t ∈ J, basicOnFibres r s (ball p δ) (v t)) := by
  obtain ⟨t₁,ht₁,t₂,ht₂,U,A,H,W,L⟩ := hsys.analytic_chart hm hp
  have hf_all : ∀ x ∈ B, ContDiffAt ℝ 2 (u t₁) x :=
    fun x hx => (hsys.analytic t₁ ht₁ x hx).contDiffAt
  have hg_all : ∀ x ∈ B, ContDiffAt ℝ 2 (u t₂) x :=
    fun x hx => (hsys.analytic t₂ ht₂ x hx).contDiffAt
  have hdisc : ∀ z ∈ U, H (pair (u t₁) (u t₂) z) 0 * H (pair (u t₁) (u t₂) z) 2 =
      H (pair (u t₁) (u t₂) z) 1 ^ 2 := by
    intro z hz
    have hzB : z ∈ B := L.sub hz
    obtain ⟨y,hy,hne⟩ := ((Snapshot.rank_two_test (mem_arc (u t₁) (u t₂) hz)).mp
      (L.pencil.chart.varies U Subset.rfl L.pencil.chart.dom z hz)).1
    have hyU : y ∈ U := (on_arc hy).1
    obtain ⟨r₁,hg₁,_⟩ := L.pencil.chart.image z hz
    obtain ⟨r₂,hg₂,_⟩ := L.pencil.chart.image y hyU
    rw [pair_eq_iff.mpr (on_arc hy).2] at hg₂
    have hdiff : gram (u t₁) (u t₂) y - gram (u t₁) (u t₂) z = (r₂ - r₁) • H (pair (u t₁) (u t₂) z) := by
      rw [hg₁,hg₂,sub_smul]; abel
    have hrne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr fun he => hne (by rw [hg₁,hg₂,he])
    have hyB : y ∈ arc a b B z :=
      (L.transfer U Subset.rfl _ Six.Pencil.Fits.arc).lower z hz y hyU hy
    have hda : Snapshot.disc (gram a b y - gram a b z) = 0 :=
      (hsys.singular_iff hm).mp hreg1 z hzB y hyB
    obtain ⟨c₁,c₂,hc⟩ := hsys.toChart.gradient_arc hf_all (hsys.basic t₁ ht₁) hzB
    obtain ⟨d₁,d₂,hd⟩ := hsys.toChart.gradient_arc hg_all (hsys.basic t₂ ht₂) hzB
    have htr : gram (u t₁) (u t₂) y - gram (u t₁) (u t₂) z =
        gramAction c₁ c₂ d₁ d₂ (gram a b y - gram a b z) := by
      rw [gram_transform (hc y hyB) (hd y hyB),
        gram_transform (hc z (mem_arc a b hzB)) (hd z (mem_arc a b hzB)),← map_sub]
    have hdz : Snapshot.disc (gram (u t₁) (u t₂) y - gram (u t₁) (u t₂) z) = 0 := by
      rw [htr,Snapshot.disc_transform,hda,mul_zero]
    rw [hdiff,Snapshot.disc_smul] at hdz
    have h0 := (mul_eq_zero.mp hdz).resolve_left (pow_ne_zero 2 hrne)
    unfold Snapshot.disc at h0
    linarith
  have hbuild : ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
      0 < δ ∧ ball p δ ⊆ U ∧
      LineChart (ball p δ) r s A' vertical W' V' ∧
      (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
      (∀ y ∈ ball p δ, V' (pair r s y) 0 = 0) ∧
      Same (ball p δ) (u t₁) (u t₂) r s := by
    by_cases hH2 : H (pair (u t₁) (u t₂) p) 2 ≠ 0
    · exact of_pencil_H2 L.pencil L.mark hdisc hH2
    · push Not at hH2
      have hH0 : H (pair (u t₁) (u t₂) p) 0 ≠ 0 := by
        intro hz0
        have hd0 := hdisc p L.mark
        rw [hz0,hH2,zero_mul] at hd0
        have h1 : H (pair (u t₁) (u t₂) p) 1 = 0 := sq_eq_zero_iff.mp hd0.symm
        apply L.pencil.ne p L.mark
        funext i; fin_cases i
        · exact hz0
        · exact h1
        · exact hH2
      have hpair_sw (z : Point) : swapL (pair (u t₂) (u t₁) z) = pair (u t₁) (u t₂) z := by
        funext i; fin_cases i <;> rfl
      have hdisc_sw : ∀ z ∈ U,
          (swapP ∘ H ∘ swapL) (pair (u t₂) (u t₁) z) 0 *
            (swapP ∘ H ∘ swapL) (pair (u t₂) (u t₁) z) 2 =
          (swapP ∘ H ∘ swapL) (pair (u t₂) (u t₁) z) 1 ^ 2 := by
        intro z hz
        simp only [Function.comp_apply,hpair_sw,swapP,Matrix.cons_val]
        linarith [hdisc z hz]
      obtain ⟨δ,r,s,A',W',V',hδ,hsub,hline,horth,hnd,hsm⟩ :=
        of_pencil_H2 (pencil_swap L.pencil) L.mark hdisc_sw
          (by simpa [Function.comp_apply,hpair_sw,swapP] using hH0)
      exact ⟨δ,r,s,A',W',V',hδ,hsub,hline,horth,hnd,
        TranslationODE.Same.trans (fun _ _ _ _ => and_comm) hsm⟩
  obtain ⟨δ,r,s,A',W',V',hδ,hsubU,hline,horth,hnd,hsame⟩ := hbuild
  have hsubB : ball p δ ⊆ B := hsubU.trans L.sub
  have hfits : Six.Pencil.Fits (ball p δ) (u t₁) (u t₂) (FiniteHeat.arcs B a b) :=
    L.transfer (ball p δ) hsubU _ Six.Pencil.Fits.arc
  have hsys_fg : Snapshot.System (ball p δ) I (u t₁) (u t₂) u :=
    ⟨⟨open_ball _ _,fun x hx => (L.pencil.chart.first x (hsubU hx)).contDiffAt,
      fun x hx => (L.pencil.chart.second x (hsubU hx)).contDiffAt,
      fun x hx => L.pencil.chart.reg x (hsubU hx)⟩,
      preconnected_ball _ _,hsys.time,
      ⟨fun t ht x hx => hsys.heat.heat t ht x (hsubB hx),
       fun t ht x hx => hsys.heat.field t ht x (hsubB hx),
       fun t ht x hx => hsys.heat.grad t ht x (hsubB hx),
       fun t ht x hx => hsys.heat.lap t ht x (hsubB hx)⟩,
      fun t ht x hx y hy z hz =>
        hsys.basic t ht x (hsubB hx) y (hfits.lower x hx y (on_arc hy).1 hy)
          z (hfits.lower x hx z (on_arc hz).1 hz),
      fun x hx => hsys.spans x (hsubB hx)⟩
  have hsys_rs : Snapshot.System (ball p δ) I r s u :=
    hsame.system (Vertical.chart hline) hsys_fg
  have hmod := Directed.models_or_translation hline horth hδ hsys_rs hi
  exact ⟨δ,r,s,A',W',V',hδ,hsubB,hline,horth,hnd,hsys_rs,hmod,
    fun J v hJ hv => Directed.coincide_global hline horth hδ hsys_rs hi hJ hv⟩

end Moving.Spatial.Parabolic
end Heat.Flows
