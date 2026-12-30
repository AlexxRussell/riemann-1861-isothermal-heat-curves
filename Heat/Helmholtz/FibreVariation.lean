module

public import Heat.Helmholtz.FibreSplit

@[expose] public section

/-! Differentiating a polynomial identity gives a linear obstruction on the promoted control variation. -/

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

def change (s : I → Batch p) (x : Ω) (z : Bool → I) (α : Bool → ℝ) (q : Poly I) :=
  readAt p x (applyAt s (pderiv (z false) q)) * α false +
  readAt p x (applyAt s (pderiv (z true) q)) * α true

lemma chain (z : Bool → I)
    (h : ∀ j, Lead (readAt p) s u x v (d i (s j)) (change s x z α (MvPolynomial.X j)))
    (q : Poly I) :
    Lead (readAt p) s u x v (d i (applyAt s q)) (change s x z α q) := by
  induction q using MvPolynomial.induction_on with
  | C j =>
    have he : d i (j : Batch p) = 0 := by
      simpa only [walk,single_one_dotProduct,vector] using
        (walk_z (p:=p) (Pi.single i 1) j)
    simp only [applyAt_C,he,change,MvPolynomial.pderiv_C,map_zero,zero_mul,add_zero]
    exact Known.zero.lead
  | add f g hf hg =>
    rw [map_add,d_add]
    have he : change s x z α (f+g) = change s x z α f + change s x z α g := by
      simp only [change,map_add]
      ring
    rw [he]
    exact hf.add hg
  | mul_X f j hf =>
    rw [map_mul,applyAt_X,d_mul]
    have he : change s x z α (f*MvPolynomial.X j) =
        change s x z α f * readAt p x (s j) +
          readAt p x (applyAt s f) * change s x z α (MvPolynomial.X j) := by
      simp only [change,MvPolynomial.pderiv_mul,map_add,map_mul,applyAt_X]
      ring
    rw [he]
    exact (hf.right (Known.coord j)).add ((h j).left (Known.poly f))

lemma forbid (z : Bool → I) (hv : Probe (readAt p) s u x v)
    (h : ∀ j, Lead (readAt p) s u x v (d i (s j)) (change s x z α (MvPolynomial.X j)))
    {q : Poly I} (he : applyAt s q = 0) : change s x z α q = 0 := by
  have hh := chain z h q
  rw [he,d_zero] at hh
  exact hv.kill Known.zero hh

end Fibre

end Heat.Helmholtz.Rational
