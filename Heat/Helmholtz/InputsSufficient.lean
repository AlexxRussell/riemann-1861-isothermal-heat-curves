module

public import Heat.Helmholtz.InputsAdapt

@[expose] public section

/-! Axial probes with zero kernel determine rational data in sheared coordinates. -/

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

variable {r : ℤ} {M : Ω → Sensors K J}

def Leads (a : K → Batch p) (u : J → Batch p) :=
  ∀ i j, Known (readAt p) (Sum.elim a u) (d i (a j))

def Tilt (a : K → Batch p) (r : ℤ) := slant r ∘ a

lemma recoverable [Finite K] (hl : Leads a u)
    (hm : Measures a u (Tilt a r) M)
    (he : ∀ z, Enough a u M b (ρ z)) : Determined (adapt p ρ r ∘ a) 0 b := by
  let F := adapt p ρ r
  let t := joined (F ∘ a) 0 b
  have h : Maps ρ F a t Sum.inl := ⟨fun z _ => adapt_value z,rfl⟩
  have hq (k : Fin n) : Known (readAt _) t (F (Tilt a r (b k))) := by
    change Known _ _ (adapt p ρ r (Tilt a r (b k)))
    rw [Tilt,Function.comp_apply,←adapt_first]
    exact Known.coord (s:=t) (Sum.inr k)
  have hu := h.eliminate hm he hq
  exact fun i j => adapt_deriv (f:=a j) (fun y => h.enlarge hu (hl y j)) i

end Parametric

end Heat.Helmholtz.Rational
