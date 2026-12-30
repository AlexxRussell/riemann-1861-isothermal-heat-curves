module

public import Heat.Flows.ReducedVariation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : ∀ z, Coeff z} {A B : ∀ z, Raw z} {R : ∀ z, Residual z} {u v : Family}


lemma Smooth.elliptic (h : Smooth p D) (he : (D p).elliptic) :
    ∀ᶠ z in 𝓝 p, (D z).elliptic :=
  (h.b.value_cont.pow 2).eventually_lt (continuousAt_const.mul h.a.value_cont) he

lemma Smooth.often (h : Smooth p D) (he : (D p).elliptic)
    (hu : Coherent p u) (hv : Coherent p v) (hne : ¬(u p = 0 ∧ v p = 0)) :
    ∃ᶠ z in 𝓝 p, evaluate z ((D z).resultant (u z) (v z)) ≠ 0 := by
  by_cases ha : u p = 0
  · exact ((hv.often (fun e => hne ⟨ha,e⟩)).and_eventually (h.elliptic he)).mono
      fun _ hz => Coeff.coprime hz.2 (Or.inr hz.1)
  exact ((hu.often ha).and_eventually (h.elliptic he)).mono
    fun _ hz => Coeff.coprime hz.2 (Or.inl hz.1)

def flat (R : Residual p) : Prop := R = ⟨0,0,0,0,0,0⟩

theorem nearby (h : Smooth p D) (he : (D p).elliptic)
    (k : SmoothResidual p R) (hne : ¬flat (R p)) :
    ∃ r : ℕ, ∃ᶠ z in 𝓝 p, Active (D z) (R z) r := by
  by_cases h₃ : (R p).r = 0 ∧ (R p).s = 0
  · have hs := (k.r.zero_near h₃.1).and (k.s.zero_near h₃.2)
    by_cases h₂ : (R p).m = 0 ∧ (R p).n = 0
    · have hm := (k.m.zero_near h₂.1).and (k.n.zero_near h₂.2)
      have h₁ : ¬((R p).u = 0 ∧ (R p).v = 0) := by
        intro hu
        apply hne
        have hh : R p = ⟨(R p).r,(R p).s,(R p).m,(R p).n,(R p).u,(R p).v⟩ := rfl
        unfold flat
        exact hh.trans (by rw [h₃.1,h₃.2,h₂.1,h₂.2,hu.1,hu.2])
      refine ⟨1,?_⟩
      exact ((h.often he k.u k.v h₁).and_eventually (hs.and hm)).mono fun _ hz =>
        .one hz.2.1.1 hz.2.1.2 hz.2.2.1 hz.2.2.2 hz.1
    exact ⟨2,((h.often he k.m k.n h₂).and_eventually hs).mono
      fun _ hz => .two hz.2.1 hz.2.2 hz.1⟩
  exact ⟨3,(h.often he k.r k.s h₃).mono fun _ hz => .three hz⟩

end Reduced
end Heat.Flows
