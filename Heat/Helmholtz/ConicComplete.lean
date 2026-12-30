module

public import Heat.Helmholtz.ConicMove

@[expose] public section

/-! The null moments detect the whole leading homogeneous jet. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Complex

variable {p : Point} {d i : ℕ} {f : germs p}

lemma resolution (w : Point) (f : germs p) :
    diff w f = const p (w 0)*dx f + const p (w 1)*dy f + const p (w 2)*dz f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  let A (j : Fin 3) := (analyticAt_const (v := w j)).mul (anaD hF (axis j))
  apply (eq_iff (anaD hF w) (((A 0).add (A 1)).add (A 2))).mpr
  filter_upwards [hF.eventually_analyticAt] with z hz
  simp only [Pi.add_apply,Pi.mul_apply,Null.D_axis hz,D_grad w hz,dot₃]
  ring

lemma full_jet (hf : f ∈ vanish p d) (hx : dx f ∈ vanish p d) (hy : dy f ∈ vanish p d)
    (hz : dz f ∈ vanish p d) : f ∈ vanish p (d+1) := by
  apply succ_jet.mpr
  refine ⟨hf,fun w => ?_⟩
  rw [resolution]
  exact (vanish p d).add_mem ((vanish p d).add_mem ((vanish p d).mul_mem_left _ hx)
    ((vanish p d).mul_mem_left _ hy)) ((vanish p d).mul_mem_left _ hz)

lemma moment_x (f : germs p) (hi : i ≤ 2*d) :
    moment d (dx f) i = (moment (d+1) f i - moment (d+1) f (i+2))/2 := by
  rw [front f hi,move₂ f hi]
  ring

lemma moment_y (f : germs p) (hi : i ≤ 2*d) :
    moment d (dy f) i = I*(moment (d+1) f i + moment (d+1) f (i+2))/2 := by
  rw [front f hi,move₂ f hi]
  linear_combination moment d (dy f) i * I_sq

lemma recover (h : TraceFree d f) (hf : f ∈ vanish p d)
    (hz : ∀ i ≤ 2*(d+1), moment (d+1) f i = 0) : f ∈ vanish p (d+1) := by
  have hx (i : ℕ) (hi : i ≤ 2*d) : moment d (dx f) i = 0 := by
    rw [moment_x f hi,hz i (by omega),hz _ (by omega),sub_zero,zero_div]
  have hy (i : ℕ) (hi : i ≤ 2*d) : moment d (dy f) i = 0 := by
    rw [moment_y f hi,hz i (by omega),hz _ (by omega),add_zero,mul_zero,zero_div]
  have hw (i : ℕ) (hi : i ≤ 2*d) : moment d (dz f) i = 0 := by
    rw [← move₁ h hi,hz _ (by omega)]
  clear hz
  induction d generalizing f with
  | zero =>
    have hz {g : germs p} (hh : ∀ i ≤ 2*0, moment 0 g i = 0) : g ∈ vanish p 0 :=
      zero_jet.mpr (ofReal_eq_zero.mp (hh 0 (le_refl _)))
    exact full_jet hf (hz hx) (hz hy) (hz hw)
  | succ d ih =>
    have aux (v : Point) (hh : ∀ i ≤ 2*(d+1), moment (d+1) (diff v f) i = 0) :
        diff v f ∈ vanish p (d+1) := by
      apply ih (h.diff v) (lower hf v)
      · intro i hi
        rw [moment_x _ hi,hh i (by omega),hh _ (by omega),sub_zero,zero_div]
      · intro i hi
        rw [moment_y _ hi,hh i (by omega),hh _ (by omega),add_zero,mul_zero,zero_div]
      intro i hi
      rw [← move₁ (h.diff v) hi,hh _ (by omega)]
    exact full_jet hf (aux _ hx) (aux _ hy) (aux _ hw)

end Heat.Helmholtz.Conic
