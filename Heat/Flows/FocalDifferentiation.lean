module

public import Heat.Flows.FocalRational

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

namespace Val

/-- Differentiation preserves regularity if it preserves the coefficient
field and sends t to an element of the coefficient field. -/
lemma derivative (h : Val P t x a) (L : Derivation ℤ K K)
    (hc : ∀ u, P.R u = 0 → P.T u = 0 → Val P t (L u) (L u))
    (ht : Val P t (L t) (L t)) : ∃ b, Val P t (L x) b := by
  induction h with
  | const hr hv => exact ⟨_,hc _ hr hv⟩
  | param => exact ⟨_,ht⟩
  | add _ _ ih ik =>
    obtain ⟨_,hu⟩ := ih
    obtain ⟨_,hv⟩ := ik
    rw [map_add]
    exact ⟨_,hu.add hv⟩
  | mul h k ih ik =>
    obtain ⟨_,hu⟩ := ih
    obtain ⟨_,hv⟩ := ik
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ⟨_,(h.mul hv).add (k.mul hu)⟩
  | neg _ ih =>
    obtain ⟨_,hu⟩ := ih
    rw [map_neg]
    exact ⟨_,hu.neg⟩
  | @inv x a h ha ih =>
    obtain ⟨_,hu⟩ := ih
    rw [Derivation.leibniz_inv,smul_eq_mul]
    exact ⟨_,(((h.inv ha).sq).neg.mul hu).congr (by ring) rfl⟩

lemma radial (h : Val P t x a) (hr : P.R t = 1) : ∃ b, Val P t (P.R x) b :=
  h.derivative _ (fun _ hu _ => by rw [hu]; exact zero _ _) (by rw [hr]; exact one _ _)

lemma transverse (h : Val P t x a) (hr : P.R t = 1) (ht : P.T t = 0) :
    ∃ b, Val P t (P.D x) b :=
  h.derivative _
    (fun _ hu hv => .const (by rw [P.comm _ hv,hu,map_zero]) (P.preserveD _ hv))
    (.const (by rw [P.comm _ ht,hr,Derivation.map_one_eq_zero]) (P.preserveD _ ht))

end Val

end Focal
end Heat.Flows
