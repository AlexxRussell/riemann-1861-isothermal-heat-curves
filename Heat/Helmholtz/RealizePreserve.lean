module

public import Heat.Helmholtz.RealizeSolution

@[expose] public section

/-! A realization obeys every polynomial identity of the prescribed family as an analytic identity. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {K : Type} {L : SystemN K} {u : K → Batch p}

variable {y : K → ℝ} {t t' : K → germs o}

def Preserves (L : SystemN K) (u : K → Batch p) (t : K → germs o) :=
  ∀ q, applyAt (extend L u) q = 0 → applyAt (extend L t) q = 0

lemma Graph.sends (h : Graph L u) (hy : Starts L u o y) :
    ∃ t : K → germs o, Solution L o y t ∧ Preserves L u t ∧
      ∃ φ : Transfer (extend L u) o, ∀ j, Send φ (u j) (t j) := by
  obtain ⟨φ,hφ⟩ := hy
  let t (j : K) := φ.map (gen (extend L u) (.inl j))
  have ht (j : K) : Send φ (u j) (t j) := Send.coord φ (.inl j)
  have he (i : Fin 3) (j : K) :
      applyAt t (L.den i j)*φ.map (gen (extend L u) (.inr (i,j))) = 1 :=
    ((Send.polynomial ht _).mul (Send.coord φ _)).eq (Send.one _) (h.inverse i j)
  have hd (i : Fin 3) (j : K) : IsUnit (applyAt t (L.den i j)) :=
    isUnit_iff_exists_inv.mpr ⟨_,he i j⟩
  have hv (j : Augment K) : Send φ (extend L u j) (extend L t j) := by
    rcases j with j|⟨i,j⟩
    · exact ht j
    have hh := (hd i j).mul_left_cancel ((he i j).trans (Ring.mul_inverse_cancel _ (hd i j)).symm)
    change Send φ (extend L u (.inr (i,j))) (Ring.inverse (applyAt t (L.den i j)))
    rw [←hh]
    exact Send.coord φ _
  refine ⟨t,⟨hφ,hd,fun i j => ?_⟩,(fun q hq =>
    (Send.polynomial hv q).eq (Send.zero _) hq),φ,ht⟩
  exact ((Send.polynomial ht _).mul ((ht j).grad i)).eq (Send.polynomial ht _) (h i j).2

lemma Graph.solution (h : Graph L u) (hy : Starts L u o y) :
    ∃ t : K → germs o, Solution L o y t ∧ Preserves L u t := by
  obtain ⟨t,ht,hp,_⟩ := h.sends hy
  exact ⟨t,ht,hp⟩

lemma Solution.evaluate (h : Solution L o y t) :
    Line.evaluate o ∘ extend L t = extend L y := by
  funext j
  rcases j with j|⟨i,j⟩
  · exact h.value j
  have he := congrArg (Line.evaluate o) (Ring.mul_inverse_cancel _ (h.den i j))
  rw [map_mul,map_one,map_applyAt,show Line.evaluate o ∘ t = y from funext h.value] at he
  have hu : IsUnit (applyAt y (L.den i j)) := isUnit_iff_exists_inv.mpr ⟨_,he⟩
  exact hu.mul_left_cancel (he.trans (Ring.mul_inverse_cancel _ hu).symm)

lemma Graph.certify [Fintype K] (h : Graph L u) (ht : Solution L o y t) (hp : Preserves L u t) :
    Starts L u o y := by
  have he : Compatible (gen (extend L u)) (extend L y) := by
    intro q hq
    have hh : applyAt (extend L u) q = 0 := by
      rw [←gen_apply,hq]
      rfl
    rw [←ht.evaluate,←map_applyAt,hp _ hh,map_zero]
  obtain ⟨φ,hφ,hd⟩ := h.invariant.image o he
  exact ⟨⟨h.invariant,φ,hd⟩,fun j => hφ (.inl j)⟩

theorem Graph.criterion [Fintype K] (h : Graph L u) :
    ∃ P : Finset (Poly (Augment K)), ∀ o y, (∀ q ∈ P, applyAt (extend L y) q = 0) ↔
      ∃! t : K → germs o, Solution L o y t ∧ Preserves L u t := by
  obtain ⟨P,hP⟩ := h.finite
  refine ⟨P,fun o y => ?_⟩
  rw [←hP]
  constructor
  · intro hy
    obtain ⟨t,ht,hp⟩ := h.solution hy
    exact ⟨t,⟨ht,hp⟩,fun _ hh => ht.unique hh.1⟩
  rintro ⟨t,⟨ht,hp⟩,_⟩
  exact h.certify ht hp

end Realize

end Heat.Helmholtz.Rational
