module

public import Heat.Flows.FieldDimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}


open Quadratic
variable {J : Set ℝ} {P Q v w : Point} {z : ℝ → Scalar}

theorem solution_dimension (h : Chart B f g) (hb : B.Nonempty) (hj : J.Nonempty)
    {R : (ℝ → Scalar) → Prop}
    (he : ∀ z, R z ↔ ∃! v, Agrees B J z (solution f g P Q v)) : Dimension B J R 3 := by
  refine dimension_of_solution (F := solution f g P Q) ?_ ?_ he ?_
  · intro v w t x
    simp only [solution,evolve,eval,map_add,Pi.add_apply]
    ring
  · intro c v t x
    simp only [solution,evolve,eval,map_smul,Pi.smul_apply,smul_eq_mul]
    ring
  intro v w hv
  obtain ⟨t,ht⟩ := hj
  exact evolve_injective (action P Q) t (eval_injective h hb (hv t ht))

/-- The presence of one point of rank four fixes the dimension of
the arc-basic heat space on every connected open time interval. -/
theorem System.arc_dimension (h : System B I a b u) (hmax : Maximal B a b)
    (hi : IsOpen J) (hc : IsPreconnected J) (hn : J.Nonempty) :
    Dimension B J (fun z => ClassicalOn B J z ∧ ∀ r ∈ J, basicOnArcs a b B (z r)) 3 := by
  obtain ⟨p,hp,h₀⟩ := hmax
  have hm : Maximal B a b := ⟨p,hp,h₀⟩
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans p hp)
  have ha : Active B (u t) (u s) := ⟨p,hp,hr⟩
  obtain ⟨hq,P,Q,he⟩ := h.closed hm ht hs ha
  exact solution_dimension hq ⟨p,hp⟩ hn (P := P) (Q := Q)
    (fun _ => h.solution_iff hm ht hs ha he hi hc hn)

theorem System.whole_dimension (h : System B I a b u) (hmax : Maximal B a b)
    (hb : ∀ t ∈ I, basicOnFibres a b B (u t))
    (hi : IsOpen J) (hc : IsPreconnected J) (hn : J.Nonempty) :
    Dimension B J (fun z => ClassicalOn B J z ∧ ∀ r ∈ J, basicOnFibres a b B (z r)) 3 := by
  obtain ⟨p,hp,h₀⟩ := hmax
  have hm : Maximal B a b := ⟨p,hp,h₀⟩
  obtain ⟨t,ht,s,hs,hr⟩ := spanning_pair (h.spans p hp)
  have ha : Active B (u t) (u s) := ⟨p,hp,hr⟩
  obtain ⟨hq,P,Q,he⟩ := h.closed hm ht hs ha
  apply solution_dimension hq ⟨p,hp⟩ hn (P := P) (Q := Q)
  intro z
  have hi' := h.solution_iff hm ht hs ha he (z := z) hi hc hn
  constructor
  · rintro ⟨hu,hw⟩
    exact hi'.mp ⟨hu,fun _ hs' => on_components (hw _ hs')⟩
  rintro hh
  obtain ⟨v,hv,_⟩ := hh
  exact ⟨hv.classical h.dom hi (he.classical hq hi v),hv.whole (hb t ht) (hb s hs)⟩

end Snapshot
end Heat.Flows
