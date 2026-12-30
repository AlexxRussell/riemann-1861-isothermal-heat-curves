module

public import Heat.Flows.SixNilpotent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}
variable {B : Set Point} {a b u : Scalar} {x : Point}

variable {E : Point → Point → Prop} {I : Set ℝ} {t : ℝ} {w : ℝ → Scalar}
open Snapshot


def advance (s : ℝ) (f : Scalar) (t : ℝ) (x : Point) : ℝ :=
  f x + (t-s)*laplacian f x + (t-s)^2/2*laplacian (laplacian f) x +
    (t-s)^3/6*laplacian (laplacian (laplacian f)) x

lemma advance_start (t : ℝ) (f : Scalar) (x : Point) : advance t f t x = f x := by
  simp [advance]

lemma advance_congr (ho : IsOpen B) (he : EqOn a b B) (s t : ℝ) :
    EqOn (advance s a t) (advance s b t) B := by
  intro x hx
  have hl (u v : Scalar) (h : EqOn u v B) : EqOn (laplacian u) (laplacian v) B :=
    fun _ hy => lap_congr (h.eventuallyEq_of_mem (ho.mem_nhds hy))
  rw [advance,advance,he hx,hl _ _ he hx,hl _ _ (hl _ _ he) hx,
    hl _ _ (hl _ _ (hl _ _ he)) hx]

theorem transport (ho : IsOpen B) (hi : IsOpen I) (hj : IsPreconnected I)
    (ht : t ∈ I) (hw : solves B E I w) (hz : ∀ s ∈ I, EqOn (laplacian^[4] (w s)) 0 B) :
    Agrees B I w (advance t (w t)) := by
  intro r hr x hx
  let G := fun s => advance s (w s) r x
  have hd : ∀ s ∈ I, HasDerivAt G 0 s := by
    intro s hs
    have h₁ := hw.lap ho hi
    have h₂ := h₁.lap ho hi
    have h₃ := h₂.lap ho hi
    have e : HasDerivAt (fun z : ℝ => r-z) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub r
    have de : HasDerivAt (fun z => timeLap (timeLap (timeLap w)) z x) 0 s :=
      (h₃.1.heat s hs x hx).2.congr_deriv (hz s hs hx)
    apply ((((hw.1.heat s hs x hx).2.add (e.mul (h₁.1.heat s hs x hx).2)).add
      (((e.pow 2).div_const 2).mul (h₂.1.heat s hs x hx).2)).add
        (((e.pow 3).div_const 6).mul de)).congr_deriv
    simp only [timeLap,Pi.pow_apply]
    ring
  exact (advance_start r (w r) x).symm.trans (constant_on_interval hi hj hd r hr t ht)

end Six
end Heat.Flows
