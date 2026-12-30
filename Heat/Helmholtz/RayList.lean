module

public import Heat.Helmholtz.RayOrder

@[expose] public section

/-! There are at most six marked directions in the finite conic chart. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Conic (direction)
open ScalarJet (GA)
open Heat.Helmholtz.Invertible (bend Fails Valid Bin)
open Polynomial
variable {o : Point} {H : Fin 3 → germs o} {S : Invertible.Sheet H} {z : ℂ} {R : GA o}


lemma label (hs : Valid S) : ∃ t, Nonempty (LabelsAt S t) := by
  classical
  let P := (bend S.m S.l).map (ScalarJet.read o)
  let Z := P.roots.toFinset.filter (fun z => Fails H (direction (some z)))
  have hd : Z.card ≤ 6 := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans (Invertible.bend_degree _ _)))
  let e : Fin Z.card ≃ Z := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  have hp (i : Fin Z.card) :
      ∃ R j, ScalarJet.read o R = (e i).val ∧ Named S j R := by
    obtain ⟨R,hR⟩ := hs.roots (e i).val (Finset.mem_filter.mp (e i).property).2
    obtain ⟨j,hj⟩ := named hs hR
    exact ⟨R,j,hR.value,hj⟩
  choose R j hR hj using hp
  refine ⟨⟨⟨Z.card,by omega⟩,j⟩,⟨⟨R,hj,?_⟩⟩⟩
  intro z hz
  have he : z ∈ Z := by
    obtain ⟨R,hR⟩ := hs.roots z hz
    refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hs.bend_ne).mpr ?_),hz⟩
    rw [Polynomial.IsRoot.def,←hR.value,eval_map_apply,hR.base,map_zero]
  obtain ⟨i,hi⟩ := e.surjective ⟨z,he⟩
  exact ⟨i,(hR i).trans (congrArg Subtype.val hi)⟩

end Ray

end Heat.Helmholtz.Rational
