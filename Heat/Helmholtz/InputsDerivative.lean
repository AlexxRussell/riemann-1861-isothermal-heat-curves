module

public import Heat.Helmholtz.InputsSplit

@[expose] public section

/-! Directional derivatives under a change of finite rational coordinates. -/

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
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

def Carries (t : J → Batch p) (s : I → Batch p) :=
  ∀ j, Known (readAt p) t (s j)

lemma int_zero (p : Ω → Point) (i : Fin 3) (j : ℤ) : d i (j : Batch p) = 0 := by
  simpa only [walk,single_one_dotProduct,vector] using
    (walk_z (p:=p) (Pi.single i 1) j)

lemma poly_diff (h : Carries t s)
    (hd : ∀ j, Known (readAt p) t (d i (s j))) (q : Poly I) :
    Known (readAt p) t (d i (applyAt s q)) := by
  induction q using MvPolynomial.induction_on with
  | C j => rw [applyAt_C,int_zero];exact Known.zero
  | add f g hf hg => rw [map_add,d_add];exact hf.add hg
  | mul_X f j hf =>
    rw [map_mul,applyAt_X,d_mul]
    exact (hf.mul (h j)).add ((keep_known h (Known.poly f)).mul (hd j))

lemma transfer_diff (h : Carries t s)
    (hd : ∀ j, Known (readAt p) t (d i (s j)))
    (hf : Known (readAt p) s f) :
    Known (readAt p) t (d i f) := by
  obtain ⟨a,b,ha,hb⟩ := hf
  apply (keep_known h (Known.poly a)).cancel ha
  rw [show applyAt s a * d i f = d i (applyAt s b) - d i (applyAt s a)*f by
    rw [←hb,d_mul,add_sub_cancel_left]]
  exact (poly_diff h hd b).sub ((poly_diff h hd a).mul (keep_known h ⟨a,b,ha,hb⟩))

end Parametric

end Heat.Helmholtz.Rational
