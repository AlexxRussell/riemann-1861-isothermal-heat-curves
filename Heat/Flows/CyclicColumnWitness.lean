module

public import Heat.Flows.CyclicColumnSignal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

open Thermal
variable {H : Point → Coeff n} {c : Coeff n} {t : ℝ}

open Fixed Heat.Helmholtz

lemma transfer_direction {l m : Scalar} {d : Point} (ch : Chart B a b)
    (hx : x ∈ B) (hl : spatial B (arcs B a b) l) (hm : spatial B (arcs B a b) m)
    (hr : regular l m x) (hd : Fixed.direction a b x d) : Fixed.direction l m x d := by
  obtain ⟨r,w,h₁⟩ := ch.gradient_arc (fun _ hy => (hl.1 _ hy).contDiffAt) (arcs_iff.mp hl.2) hx
  obtain ⟨u,v,h₂⟩ := ch.gradient_arc (fun _ hy => (hm.1 _ hy).contDiffAt) (arcs_iff.mp hm.2) hx
  specialize h₁ x (mem_arc _ _ hx)
  specialize h₂ x (mem_arc _ _ hx)
  have hn := ((regular_transform h₁ h₂).mp hr).1
  unfold Fixed.direction
  by_contra! hz
  simp only [h₁,h₂,add_dotProduct,smul_dotProduct,smul_eq_mul] at hz
  rcases hd with ha|hb
  · apply mul_ne_zero hn ha
    linear_combination v*hz.1 - w*hz.2
  apply mul_ne_zero hn hb
  linear_combination r*hz.2 - u*hz.1

theorem ColumnOn.witness (h : ColumnOn B (arcs B a b) (companion c) H)
    (ch : Chart B a b) (hd : 2 ≤ n) (hx : x ∈ B)
    (hr : regular (fun y => H y ⟨0,by omega⟩) (fun y => H y ⟨1,by omega⟩) x) :
    Witness B (arcs B a b) x n c hd H := by
  have hs : FiniteHeat.solves B (arcs B a b) univ (first c hd H) :=
    h.solves ch.dom ⟨0,by omega⟩
  refine ⟨h.spatial ch.dom,hr,h.equation,hs,?_⟩
  have h₀ := h.spatial ch.dom ⟨0,by omega⟩
  have h₁ := h.spatial ch.dom ⟨1,by omega⟩
  filter_upwards [ch.dom.mem_nhds hx,near (h₀.1 _ hx) (h₁.1 _ hx) hr] with y hy hy'
  intro J hi hn
  have hj : ClassicalOn B J (first c hd H) :=
    ⟨fun t _ => hs.1.heat t (mem_univ _),fun t _ => hs.1.field t (mem_univ _),
      fun t _ => hs.1.grad t (mem_univ _),fun t _ => hs.1.lap t (mem_univ _)⟩
  apply (Fixed.spanning_iff ch hy hj (fun t _ => arcs_iff.mp (hs.2 t (mem_univ _)))).mpr
  intro d hd'
  by_contra! hz
  have he := zero_signal h ch.dom hd hy hi hn hz
  exact (transfer_direction ch hy h₀ h₁ hy' hd').elim (· he.1) (· he.2)

end Cyclic
end Heat.Flows
