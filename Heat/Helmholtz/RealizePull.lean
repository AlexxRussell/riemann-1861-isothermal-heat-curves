module

public import Heat.Helmholtz.RealizeScale

@[expose] public section

/-! Recover label gradients on the actual chart by Cramer's rule. The same argument iterates to every order. -/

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

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

variable {X : ℕ → ℕ → Batch p} {Y : Recovery.Rows o}

lemma Send.cancel {w : Batch p} {u : germs o} (h : Send φ w u) (hu : IsUnit u)
    (hf : Cleared φ (w*f) (u*a)) : Cleared φ f a := by
  obtain ⟨v,z,hv,hz,hf⟩ := hf
  exact ⟨v*w,z*u,hv.mul h,hz.mul hu,by rw [mul_assoc,mul_assoc];exact hf⟩

lemma pull {f₁ f₂ : Batch p} {a₁ a₂ : germs o}
    (ha : Send φ f a) (hb : Send φ g b) (hr : Recovery.Regular a b)
    (h : ∀ i, Cleared φ (f₁*d i f + f₂*d i g) (a₁*Line.grad a i + a₂*Line.grad b i)) :
    Cleared φ f₁ a₁ ∧ Cleared φ f₂ a₂ := by
  have hh {q : Batch p} {x : germs o} (hq : Send φ q x) :
      Cleared φ (f₁*gram q f + f₂*gram q g)
        (a₁*(Line.grad x ⬝ᵥ Line.grad a) + a₂*(Line.grad x ⬝ᵥ Line.grad b)) := by
    convert Cleared.sum (fun i => (h i).mul (hq.grad i).cleared) using 1 <;>
      simp only [gram,vector,dotProduct,Finset.mul_sum,←Finset.sum_add_distrib] <;>
      exact Finset.sum_congr rfl fun i _ => by ring
  have aa := ha.gram ha
  have ab := ha.gram hb
  have ba := hb.gram ha
  have bb := hb.gram hb
  have hd := (aa.mul bb).sub (ab.mul ba)
  rw [Recovery.Regular,cross_dot_cross] at hr
  constructor
  · apply hd.cancel hr
    convert (bb.cleared.mul (hh ha)).sub (ab.cleared.mul (hh hb)) using 1 <;> ring
  apply hd.cancel hr
  convert (aa.cleared.mul (hh hb)).sub (ba.cleared.mul (hh ha)) using 1 <;> ring

lemma follow (ha : Send φ f a) (hb : Send φ g b) (hr : Recovery.Regular a b)
    (hX : Chart f g X) (hY : Recovery.Tracks a b Y) (h₀ : Send φ (X 0 0) (Y 0 0)) :
    ∀ i j, Cleared φ (X i j) (Y i j) := by
  have hk (i j) (he : Cleared φ (X i j) (Y i j)) :
      Cleared φ (X (i+1) j) (Y (i+1) j) ∧ Cleared φ (X i (j+1)) (Y i (j+1)) :=
    pull ha hb hr (fun l => by rw [←hX i j l,←hY i j l];exact he.grad l)
  intro i j
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact h₀.cleared
    | succ j ih => exact (hk 0 j ih).2
  | succ i ih => exact (hk i j (ih j)).1

end Realize

end Heat.Helmholtz.Rational
