module

public import Heat.Flows.TransIndependence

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


lemma moving {d e k : ℝ} (hi : IsOpen I) (ht : I.Nonempty)
    (hn : d ≠ 0 ∨ e ≠ 0) :
    ∃ t ∈ I, exp (k*t)*(d + t*e) ≠ 0 := by
  by_contra! h
  obtain ⟨u,hu,v,hv,huv⟩ := two_times hi ht
  have h₁ := (mul_eq_zero.mp (h u hu)).resolve_left (exp_pos _).ne'
  have h₂ := (mul_eq_zero.mp (h v hv)).resolve_left (exp_pos _).ne'
  have he : e = 0 := (mul_eq_zero.mp (show (u-v)*e = 0 by linear_combination h₁ - h₂)).resolve_left
    (sub_ne_zero.mpr huv)
  rw [he,mul_zero,add_zero] at h₁
  exact hn.elim (· h₁) (· he)

lemma active_of_modes {d e k A B C G H h : ℝ} (hi : IsOpen I) (ht : I.Nonempty)
    (hm : ∀ t ∈ I, M t s = exp (k*t)*(d+t*e)) (hn : d ≠ 0 ∨ e ≠ 0)
    (hl : ∀ t ∈ I, row L M t s h = A + B*t + C*t^2 + exp (k*t)*(G+t*H)) (hc : C ≠ 0) :
    active I L M s h := by
  obtain ⟨v,hv,hvm⟩ := moving (k := k) hi ht hn
  rw [← hm v hv] at hvm
  unfold active
  by_contra! h₀
  let w := row L M v s h / M v s
  apply hc
  apply independence (A := A) (B := B) (k := k) (D := d*w-G) (F := e*w-H) hi ht
  intro t hu
  have he : row L M t s h = M t s*w := by
    unfold w
    rw [← mul_div_assoc]
    exact (eq_div_iff hvm).mpr (sub_eq_zero.mp (h₀ t hu v hv))
  rw [hm t hu,hl t hu] at he
  linear_combination he

end Transnormal
end Heat.Flows
