module

public import Heat.Flows.CrossedExample
public import Heat.Flows.SplitDifferentiation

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


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

lemma nonconstant_iff (hl : Good J I L) (ho : IsOpen J) (hs : s ∈ J)
    (hi : IsOpen I) (hj : IsPreconnected I) :
    (∃ t ∈ I, ∃ v ∈ I, deriv (L t) s ≠ deriv (L v) s) ↔
      ∃ t ∈ I, deriv (fun v => deriv (L v) s) t ≠ 0 := by
  constructor
  · rintro ⟨t,ht,v,hv,hne⟩
    by_contra! h
    exact hne (hi.is_const_of_deriv_eq_zero hj
      (fun _ hu => ((hl.dx ho hi).has_time hu hs).differentiableAt.differentiableWithinAt)
      h ht hv)
  rintro ⟨t,ht,hd⟩
  by_contra! h
  have he : (fun v => deriv (L v) s) =ᶠ[𝓝 t] fun _ => deriv (L t) s :=
    (hi.eventually_mem ht).mono fun _ hu => h _ hu t ht
  exact hd (he.deriv_eq.trans (deriv_const _ _))

theorem spanning_iff (h : Chart B a b) (hc : IsConnected B) (hi : IsOpen I)
    (hj : IsPreconnected I) (hl : Good (a '' B) I L) (d : ℝ) :
    (∀ x ∈ B, Spanning (lifted a b L d) I x) ↔
      d ≠ 0 ∧ ∀ s ∈ a '' B, ∃ t ∈ I, deriv (fun v => deriv (L v) s) t ≠ 0 := by
  have ho : IsOpen (a '' B) := by
    rw [← fst_image a b]
    exact proj_open 0 (Transnormal.image h hc.isPreconnected).1
  obtain ⟨x,hx⟩ := hc.nonempty
  constructor
  · intro hw
    refine ⟨((spans h hx hl d).mp (hw x hx)).1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (nonconstant_iff hl ho (mem_image_of_mem _ hy) hi hj).mp
      ((spans h hy hl d).mp (hw y hy)).2
  rintro ⟨hd,hh⟩ y hy
  exact (spans h hy hl d).mpr ⟨hd,(nonconstant_iff hl ho (mem_image_of_mem _ hy) hi hj).mpr
    (hh _ (mem_image_of_mem _ hy))⟩

end Crossed
end Transnormal
end Heat.Flows
