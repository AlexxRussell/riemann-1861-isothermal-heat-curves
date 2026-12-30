module

public import Heat.Helmholtz.InputsTransport

@[expose] public section

/-! Sufficient measurements determine every missing entry by family-wide rational elimination. -/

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

abbrev Sensors (K J : Type) := K → (J → ℝ) →ₗ[ℝ] ℝ

def Measures (s : I → Batch p) (u : J → Batch p) (q : K → Batch p) (M : Ω → Sensors K J) :=
  ∀ x w, Probe (readAt p) s u x w → ∀ j, Lead (readAt p) s u x w (q j) (M x j w)

def Enough (s : I → Batch p) (u : J → Batch p) (M : Ω → Sensors K J) (b : Fin n → K)
    (x : Ω) := Sees (variations s u x) (M x ∘ b)

lemma Maps.eliminate [Finite L] (h : Maps ρ F s t' g)
    {M : Ω → Sensors K J} {q : K → Batch p} (hm : Measures s u q M)
    (he : ∀ z, Enough s u M b (ρ z))
    (hq : ∀ k, Known (readAt p') t' (F (q (b k)))) :
    ∀ j, Known (readAt p') t' (F (u j)) := by
  apply reconstruct (u:=F ∘ u)
  intro z v hv
  have hw := h.probe hv
  exact he z _ hw fun k => hv.kill (hq k) (h.lead (hm _ _ hw _))

omit [Fintype J] in
lemma Maps.enlarge (h : Maps ρ F s t' g)
    (hu : ∀ j, Known (readAt p') t' (F (u j)))
    (hf : Known (readAt p) (Sum.elim s u) f) : Known (readAt p') t' (F f) := by
  let F' := Sum.elim s u
  have ht : Carries t' (F ∘ F') := by
    rintro (j|j)
    · exact h.known (Known.coord j)
    exact hu j
  have h' : Maps ρ F F' (F ∘ F') id := ⟨h.read,rfl⟩
  exact keep_known ht (h'.known hf)

end Parametric

end Heat.Helmholtz.Rational
