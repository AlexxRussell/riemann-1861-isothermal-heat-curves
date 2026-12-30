module

public import Heat.Helmholtz.FibrePrefix

@[expose] public section

/-! A single regular algebraic constraint closes every derivative of the marked state. -/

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

open MvPolynomial (pderiv)
variable [Fintype J] {v : J → ℝ} {i : Fin 3} {α : Bool → ℝ}

open Conic (Direction Isotropic)
open Ray (Readout Picks Resolves Source Seen Sense unknown controls)
variable {q V : Direction} {R : Readout} {z : ℂ} {D : Source p}

open Ray (readVec LabelsAt Pattern Extended prefixState extension jet_iterate)
open Heat.Helmholtz.Invertible (Valid)
variable {S : ∀ x, Invertible.Sheet (readVec D.modes x)}
  {t : Pattern} {M : ∀ x, LabelsAt (S x) t}

lemma complete (M : ∀ x, LabelsAt (S x) t) (R : Readout) (m : ℕ) :
    Ray.Complete (prefixState M R m) S := by
  have hi (j) : Known (readAt p) (prefixState M R m) (extension M j) :=
    Known.coord (s:=prefixState M R m) (.inl j)
  intro x z hz
  obtain ⟨Y,b,h₁,h₂,h₃,h₄,h₅⟩ := Ray.complete_marks M x z hz
  exact ⟨Y,b,h₁,h₂,h₃,keep_known hi h₄,keep_known hi h₅⟩

def Blocks (s : Prefix K m → Batch p) (e : Poly (Prefix K m)) (b : Bool) :=
  applyAt s e = 0 ∧ Good (readAt p) (applyAt s (pderiv (tip m b) e))

lemma blocked (M : ∀ x, LabelsAt (S x) t)
    (hs : ∀ x, Valid (S x)) (hr : ∀ x, Resolves R (readVec D.modes x))
    {e : Poly (Prefix (Extended t) m)} {b : Bool}
    (hb : Blocks (prefixState M R (m+1)) e b) :
    Seen (prefixState M R (m+1)) (12+(m+1)+1) D := by
  have h := Ray.line_rule M hs hr (m+1)
  refine Ray.determine h (fun x w hv => Ray.recover_packet hv ?_)
  obtain ⟨q,V,hq,hk,hR⟩ := hr x
  have he : V ≠ 0 := fun hh => hR.1 (congrFun hh _)
  obtain ⟨z,hz⟩ := Ray.wave_sense (by omega) h hv (hs x) (complete M R (m+1)) hq he hk
  have ht : z * V R.mode * q R.along ^ (12+m) = 0 := by
    apply packet_zero hq hR (t:=prefixState M R (m+1)) e _ b (hb.2 x)
    intro i
    exact tip_rule (i:=i) hv (contraction (n:=12+m) (hz R.mode) i)
      (lower M hs hr m) hb.1
  have h₀ := (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right
    (pow_ne_zero _ hR.2.1))).resolve_right hR.1
  intro i
  have hf := hz i
  rw [h₀,zero_mul,Wave.model_zero] at hf
  have hu := (Ray.graded_packet (by omega) h hv 0 i).now.sub hf
  rw [sub_self,sub_zero] at hu
  exact hu.base hv Jet.zero

theorem rigid (M : ∀ x, LabelsAt (S x) t)
    (hs : ∀ x, Valid (S x)) (hr : ∀ x, Resolves R (readVec D.modes x))
    {e : Poly (Prefix (Extended t) m)} {b : Bool}
    (hb : Blocks (prefixState M R (m+1)) e b) : Ray.Closed (prefixState M R (m+1)) := by
  intro j
  by_cases he : ∃ b, j = tip m b
  · obtain ⟨b,rfl⟩ := he
    exact control_step (blocked M hs hr hb) (k:=12+m) (by omega) R b
  exact lower M hs hr m j (not_exists.mp he)

end Fibre

end Heat.Helmholtz.Rational
