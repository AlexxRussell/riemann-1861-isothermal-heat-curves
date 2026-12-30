module

public import Heat.Flows.CrossedSeparation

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

lemma law_split {S : Set Labels} (ho : IsOpen S) (hl : Good (proj 0 S) I L)
    (hm : Good (proj 0 S) I M) (he : LawOn S I metric driftField L M)
    (ha : ∀ s ∈ proj 0 S, 0 < s) (ht : t ∈ I) (hs : s ∈ proj 0 S) :
    time L t s = radial (fun r => 1/r) (L t) s ∧
    time M t s = radial (fun r => 1/r) (M t) s ∧ deriv (M t) s = 0 := by
  obtain ⟨q,hq,rfl⟩ := hs
  have hd := ha _ (mem_proj 0 hq)
  have hv : ∀ᶠ y in 𝓝 (q 1), Function.update q 1 y ∈ S :=
    (update_analytic q 1 (q 1)).continuousAt.eventually
      (ho.eventually_mem (by simpa using hq))
  let R := radial (fun r => 1/r)
  have hh : ∀ᶠ z in 𝓝 (q 1),
      time L t (q 0) - R (L t) (q 0) + z*(time M t (q 0) - R (M t) (q 0)) =
        2 * deriv (M t) (q 0) / q 0 * (sin z * cos z) := by
    filter_upwards [hv] with z hz
    have h := he t ht _ hz
    rw [reduced (p := Function.update q 1 z) (hl.spatial _ ht _ (mem_proj 0 hz))
      (hm.spatial _ ht _ (mem_proj 0 hz))] at h
    simp only [Function.update_self,Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at h
    unfold R
    linear_combination h
  obtain ⟨he₁,he₂,hz⟩ := independent hh
  refine ⟨sub_eq_zero.mp he₁,sub_eq_zero.mp he₂,?_⟩
  have hm' := (div_eq_zero_iff.mp hz).resolve_right hd.ne'
  exact (mul_eq_zero.mp hm').resolve_left two_ne_zero

end Crossed
end Transnormal
end Heat.Flows
