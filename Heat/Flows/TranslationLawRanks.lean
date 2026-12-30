module

public import Heat.Flows.TranslationLawRealize
public import Heat.Flows.SnapshotWhole

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.RadialModes
open Quadratic Bivariate FiniteHeat
open scoped ContDiff

variable {B U D : Set Point} {p x y : Point} {ρ : ℝ} {a b f g r s : Scalar}
  {I : Set ℝ} {u v : ℝ → Scalar} {E : Point → Point → Prop} {R : Motion}

variable {P : Model} {k d l : ℝ} {ζ F : ℂ → ℂ} {C : ℂ}

theorem Same.ranks (h : Same B a b f g) (ha : Snapshot.Chart B a b)
    (hf : Snapshot.Chart B f g) (hx : x ∈ B) :
    arcRank a b B x = arcRank f g B x ∧ globalRank a b B x = globalRank f g B x := by
  have h₁ : basicOnFibres a b B f :=
    fun _ hy _ hz he => (pair_eq_iff.mp ((h.pair hy hz).mp he)).1
  have h₂ : basicOnFibres a b B g :=
    fun _ hy _ hz he => (pair_eq_iff.mp ((h.pair hy hz).mp he)).2
  have he := ha.change hf.left hf.right (on_components h₁) (on_components h₂) hx (hf.reg _ hx)
  have hh := ha.global_change hf.left hf.right h₁ h₂ hx (hf.reg _ hx)
  rw [h.levels Subset.rfl hx] at hh
  exact ⟨he.2.1,hh.1.symm⟩

lemma Transport.global_rank (R : Motion) (h : Snapshot.Chart B f g) (x : Point) :
    globalRank (f ∘ R.act) (g ∘ R.act) (R.act ⁻¹' B) x = globalRank f g B (R.act x) := by
  let C := R.act ⁻¹' fibre f g B (R.act x)
  have he : (gram (f ∘ R.act) (g ∘ R.act)) '' C = (gram f g ∘ R.act) '' C := by
    apply image_congr
    intro y hy
    have hb : R.act y ∈ B := hy.1
    simp only [gram,Function.comp_apply,R.grad_at ((h.left _ hb).differentiableAt (by decide)),
      R.grad_at ((h.right _ hb).differentiableAt (by decide)),R.scalar]
  have hh := he.trans (image_image (gram f g) R.act C).symm
  unfold C at hh
  rw [R.image] at hh
  exact congrArg (fun S => 1 + Module.finrank ℝ (vectorSpan ℝ S)) hh

theorem Presentation.ranks (H : Presentation B a b R P f g) (ha : Snapshot.Chart B a b)
    (hx : x ∈ B) (hr : TwoRanks f g (R.act ⁻¹' B) (R.rev.act x)) : TwoRanks a b B x := by
  have hm : R.act (R.rev.act x) ∈ B := by rw [R.act_rev]; exact hx
  have hh : Snapshot.Chart (R.act ⁻¹' B) f g := ⟨H.chart.dom,
    fun _ hy => (H.chart.first _ hy).contDiffAt,fun _ hy => (H.chart.second _ hy).contDiffAt,
    H.chart.reg⟩
  obtain ⟨he,hf⟩ := H.same.ranks (R.chart ha) hh (x := R.rev.act x) hm
  rw [R.arc_rank ha hm,R.act_rev] at he
  rw [Transport.global_rank R ha,R.act_rev] at hf
  exact ⟨he.trans hr.1,hf.trans hr.2⟩

theorem Models.ranks (h : Models B a b) (ha : Snapshot.Chart B a b) (hx : x ∈ B) :
    TwoRanks a b B x := by
  have hm (R : Motion) : R.rev.act x ∈ R.act ⁻¹' B := by rw [mem_preimage,R.act_rev]; exact hx
  rcases h with ⟨R,k,l,C,F,ζ,hF,he⟩|⟨R,k,θ,hk,hθ,he⟩
  · exact Presentation.ranks ⟨hF.branch.chart,he⟩ ha hx (hF.branch.ranks (hm R))
  exact Presentation.ranks ⟨Helix.chart hθ hk,he⟩ ha hx (Helix.ranks hθ (hm R) hk)

end TranslationODE
end Heat.Flows
