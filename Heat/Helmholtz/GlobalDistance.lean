module

public import Heat.Helmholtz.PairNormal
public import Heat.Helmholtz.EnvelopeScalar

@[expose] public section

/-! Analytic descent through a distance label holds on every connected open domain. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {μ ν σ d z : ℝ}
  {p : Point} {A : Support} {F : ℝ → ℝ}

lemma DistanceLabel.descend (h : DistanceLabel B A z) (ho : IsOpen B)
    (hc : IsPreconnected B) (ha : EigenOn B a μ) (he : ∀ x ∈ B, A.aligns a x) :
    ∃ F, RadialProfile B a μ A z F := by
  have hr : AnalyticOnNhd ℝ (A.dist z) B := fun _ hx => h.ana hx
  have hn : ∀ x ∈ B, gradient (A.dist z) x ≠ 0 :=
    fun _ hx => Support.grad_ne h.valid (h.regular _ hx) z
  have hz : ∀ x ∈ B, tangent (A.dist z) a x = 0 := by
    intro x hx
    obtain ⟨r,hh⟩ := Support.grad_aligned h.valid (h.regular x hx) (he x hx) z
    rw [tangent,hh,map_smul,cross_self,smul_zero]
  obtain ⟨F,hF,hf⟩ := Fiber.Envelope.factor_scalar ho hc hr hn (Reg.eigen_analytic ho ha) hz
  have heq : EqOn a (F ∘ A.dist z) B := fun _ hx => hf _ hx
  refine ⟨F,hF,heq,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [← h.lap hx (hF _ (mem_image_of_mem _ hx)),
    ← lap_congr (heq.eventuallyEq_of_mem (ho.mem_nhds hx)),ha.2 _ hx,hf x hx]

theorem dependent_domain_iff (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ) (hv : Varying B a b c) :
    Triple B a b c μ ν σ ∧ ¬ Active B a b ↔
      ∃ A F G, PairNormal B a b c μ ν σ A 0 F G := by
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨A,hA⟩ := global_alignment h ho hc hn hv hh
    have ht : DistanceLabel B A 0 := ⟨hA.valid,hA.regular⟩
    obtain ⟨F,hf⟩ := ht.descend ho hc h.first hA.left
    obtain ⟨G,hg⟩ := ht.descend ho hc h.second hA.right
    have he (x) (hx : x ∈ B) := (rank_of_profile (c:=c) (ht.gradient_formula ho hx hf)
      (ht.gradient_formula ho hx hg)).mp (h.rank x hx)
    refine ⟨A,F,G,ht,hf,hg,h.third,?_,fun x hx => (he x hx).2⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (he x hx).1
  rintro ⟨_,_,_,h⟩
  exact h.triple ho hd

end Heat.Helmholtz
