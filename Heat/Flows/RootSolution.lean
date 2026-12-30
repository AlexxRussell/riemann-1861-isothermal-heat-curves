module

public import Heat.Flows.RootLift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}

variable {p q ℓ m : ℝ} {α β : ℝ → ℝ}


variable {P : Correction} {l : Labels → ℝ}

def extension (P : Correction) (s d ℓ p q : ℝ) (W : ℝ → ℝ → ℝ) : Profile :=
  mixed (fun t x => W t x + P p q t x) (curve (linear s d ℓ p q) (fun _ => q))

theorem profile (ho : IsOpen U) (hc : IsConnected U) (hi : IsOpen I) (hj : IsPreconnected I)
    (hs : s ∈ I) (hk : k ≠ 0) (hP : Particular s d k ℓ m P) :
    Good U I F ∧ Equations U I 4 d cross (base k ℓ m l) F ↔
      ∃ p q W, HeatOn (proj 0 U) I radius 4 W ∧
        ∀ t ∈ I, EqOn (F t) (extension P s d ℓ p q W t) U := by
  constructor
  · rintro ⟨hf,he⟩
    obtain ⟨W,α,β,hw,ha,hb,hg⟩ := separate ho hc hi hk hf he
    have h := (triangular ho hc.nonempty hw ha hb).mp (same_equations ho hi hg he)
    let R := P (α s) (β s)
    have hR : Good (proj 0 U) I R := hP.regular _ _ _ _
    refine ⟨α s,β s,fun t x => W t x-R t x,⟨hw.sub hR,?_⟩,?_⟩
    · intro t ht x hx
      apply sub_eq_zero.mp
      obtain ⟨e₁,e₂⟩ := h.explicit ha hb hi hj hs ht
      change errorTerm radius 4 (fun t x => W t x-R t x) t x = 0
      rw [sub_error hw hR ht hx,h.bottom _ ht _ hx,e₁,e₂,hP.evolution,sub_self]
    intro t ht z hz
    obtain ⟨e₁,e₂⟩ := h.explicit ha hb hi hj hs ht
    rw [hg t ht hz]
    simp only [extension,mixed,curve,e₁,e₂,R,sub_add_cancel]
  rintro ⟨p,q,W,hw,he⟩
  have ha : Smooth I (linear s d ℓ p q) := by
    intro t _
    unfold linear
    fun_prop
  have hb : Smooth I (fun _ => q) := fun _ _ => contDiffAt_const
  have hw' := hw.good.add (hP.regular p q _ _)
  have ht : Equations U I 4 d cross (base k ℓ m l) (extension P s d ℓ p q W) := by
    apply (triangular ho hc.nonempty hw' ha hb).mpr
    refine ⟨fun t _ => (hasDerivAt_const t q).deriv,
      fun t _ => (linear_deriv _ _ _ _ _ _).deriv,?_⟩
    intro t ht x hx
    rw [add_error hw.good (hP.regular p q _ _) ht hx,hP.evolution]
    have hh : errorTerm radius 4 W t x = 0 := sub_eq_zero.mpr (hw.equation _ ht _ hx)
    rw [hh,zero_add]
  exact ⟨(hw'.mixed (curve_good ha hb)).congr ho hi (fun _ ht => (he _ ht).symm),
    same_equations ho hi (fun _ ht => (he _ ht).symm) ht⟩

end Root
end Split
end Heat.Flows
