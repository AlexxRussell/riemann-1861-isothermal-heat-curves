module

public import Heat.Helmholtz.FibreTests

@[expose] public section

/-! Every marked solution either has a free finite state or satisfies one of finitely many simple constraints as an analytic germ. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

def pointAt (p : Ω → Point) (x : Ω) : Batch p →+* germs (p x) :=
  Pi.evalRingHom (fun x => germs (p x)) x

def sample (a : K → Batch p) (x : Ω) : K → ℝ := readAt p x ∘ a

lemma from_equation {q : Poly K} (h : q ∈ equations a r l) :
    ∃ Z : Finset (Test K), ∀ x, applyAt (sample a x) q ≠ 0 →
      ∃ e ∈ Z, Simple (pointAt p x ∘ tower a r l) e := by
  obtain ⟨P,w,hP,rfl⟩ := h
  obtain ⟨N,hN⟩ := limit P
  refine ⟨choices P w N,fun x hq => ?_⟩
  let _ := Ray.char_zero (p x)
  refine choices_cover (P:=P) (w:=w) ?_ (hN _ le_rfl _ w) ?_
  · rw [←map_applyAt,hP,map_zero]
  intro hz
  have hh := congrArg (evaluate (p x)) hz
  rw [map_applyAt,map_zero] at hh
  exact hq hh

theorem partition [Finite K] (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3) :
    ∃ F : Finset (Poly K), ∃ Z : Finset (Test K), Criterion a r l F ∧
      ∀ x, Free a r l (sample a x) ∨ ∃ e ∈ Z, Simple (pointAt p x ∘ tower a r l) e := by
  classical
  obtain ⟨F,hF⟩ := criterion a r l
  choose Z hZ using fun q : ↥F => from_equation (hF.1 q.property)
  refine ⟨F,Finset.univ.biUnion Z,hF,fun x => ?_⟩
  by_cases h : Free a r l (sample a x)
  · exact Or.inl h
  rw [hF.2] at h
  push Not at h
  obtain ⟨q,hq,hn⟩ := h
  obtain ⟨e,he,hs⟩ := hZ ⟨q,hq⟩ x hn
  exact Or.inr ⟨e,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,he⟩,hs⟩

end Fibre

end Heat.Helmholtz.Rational
