module

public import Heat.Helmholtz.InputsSelect

@[expose] public section

/-! Leading constraints survive restriction of the family, coordinate changes and adjoining measurements. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Module (finrank)
variable [Fintype J] {u : J → Batch p} {w : J → ℝ}

variable {L : Type} {p' : Ω' → Point} {F : Batch p →+* Batch p'}
  {z : Ω'} {t' : L → Batch p'} {g : I → L} {r : ℝ}

structure Maps (ρ : Ω' → Ω) (F : Batch p →+* Batch p')
    (s : I → Batch p) (t' : L → Batch p') (g : I → L) : Prop where
  read : ∀ z f, readAt p' z (F f) = readAt p (ρ z) f
  link : t' ∘ g = F ∘ s

lemma Maps.poly (h : Maps ρ F s t' g) (q : Poly I) :
    applyAt t' (indexPoly g q) = F (applyAt s q) := by
  rw [indexPoly_eval,h.link,map_applyAt]

lemma Maps.known (h : Maps ρ F s t' g) (hf : Known (readAt p) s f) :
    Known (readAt p') t' (F f) := by
  obtain ⟨d,n,hd,hn⟩ := hf
  refine ⟨indexPoly g d,indexPoly g n,?_,?_⟩
  · rw [h.poly]
    exact fun z => by rw [h.read];exact hd _
  rw [h.poly,h.poly,←map_mul,hn]

lemma Maps.row (h : Maps ρ F s t' g) (a : J → Poly I) :
    form (applyAt t') (F ∘ u) (indexPoly g ∘ a) = F (form (applyAt s) u a) := by
  simp only [form,Function.comp_apply,h.poly,map_sum,map_mul]

lemma Maps.observed (h : Maps ρ F s t' g) (a : J → Poly I) :
    form (mark (readAt p') t' z) w (indexPoly g ∘ a) =
      form (mark (readAt p) s (ρ z)) w a := by
  simp only [form,Function.comp_apply,mark,RingHom.comp_apply,h.poly,h.read]

lemma Maps.lead (h : Maps ρ F s t' g)
    (hf : Lead (readAt p) s u (ρ z) w f r) :
    Lead (readAt p') t' (F ∘ u) z w (F f) r := by
  obtain ⟨d,a,hd,ha,he⟩ := hf
  refine ⟨indexPoly g d,indexPoly g ∘ a,?_,?_,?_⟩
  · rw [h.poly]
    exact fun y => by rw [h.read];exact hd _
  · rw [h.poly,h.row,←map_mul,←map_sub]
    exact h.known ha
  rw [h.observed,mark,RingHom.comp_apply,h.poly,h.read]
  exact he

lemma Maps.probe (h : Maps ρ F s t' g)
    (hw : Probe (readAt p') t' (F ∘ u) z w) : Probe (readAt p) s u (ρ z) w := by
  intro a ha
  rw [←h.observed]
  apply hw
  change Known (readAt p') t' (form _ _ _)
  rw [h.row]
  exact h.known ha

end Parametric

end Heat.Helmholtz.Rational
