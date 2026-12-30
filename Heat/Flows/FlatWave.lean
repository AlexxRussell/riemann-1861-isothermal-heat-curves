module

public import Heat.Flows.FlatFour
public import Heat.Flows.CyclicWitness

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Snapshot Heat.Helmholtz
variable {B U : Set Point} {a b l m : Scalar} {x : Point} {E : Point → Point → Prop}
    {I : Set ℝ} {t s : ℝ} {M N : Law}


def roots : FiniteHeat.Coeff 2 := ![0,1]

def column (l m : Scalar) (x : Point) : FiniteHeat.Coeff 2 := ![l x + m x,m x]

def wave (l m : Scalar) (t : ℝ) (x : Point) := l x + exp t * m x

lemma companion_roots (v : FiniteHeat.Coeff 2) :
    Cyclic.companion roots v = ![v 1,v 1] := by
  funext i
  fin_cases i
  · rfl
  change (∑ j, roots j * v j) = v 1
  simp [roots,Fin.sum_univ_two]

lemma first_wave (l m : Scalar) :
    Cyclic.first roots (by decide) (column l m) = wave l m := by
  funext t x
  let W := fun s : ℝ => (![wave l m s x, exp s*m x] : FiniteHeat.Coeff 2)
  have hw : ∀ s ∈ (univ : Set ℝ), HasDerivAt W (Cyclic.companion roots (W s)) s := by
    intro s _
    rw [companion_roots]
    apply hasDerivAt_pi.mpr
    intro i
    have hd := (Real.hasDerivAt_exp s).mul_const (m x)
    fin_cases i
    · exact hd.const_add (l x)
    · exact hd
  obtain ⟨v,hv⟩ := evolve_unique _ isOpen_univ isPreconnected_univ (mem_univ 0) hw
  have h₀ := hv 0 (mem_univ _)
  rw [evolve_zero] at h₀
  have he : column l m x = v := by simpa [column,W,wave] using h₀
  rw [Cyclic.first,he,← hv t (mem_univ _)]
  rfl

lemma wave_grad (hl : AnalyticAt ℝ l x) (hm : AnalyticAt ℝ m x) (s : ℝ) :
    gradient (wave l m s) x = (1:ℝ) • gradient l x + exp s • gradient m x := by
  unfold wave
  simpa only [one_mul,add_zero] using
    grad_affine hl.differentiableAt hm.differentiableAt 1 (exp s) 0

lemma wave_lap (ho : IsOpen B) (hl : EigenOn B l 0) (hm : EigenOn B m 1)
    (hx : x ∈ B) (s : ℝ) : laplacian (wave l m s) x = exp s*m x := by
  have ha := Reg.eigen_analytic ho hl
  have hb := Reg.eigen_analytic ho hm
  unfold wave
  simpa only [one_mul,add_zero,hl.2 x hx,hm.2 x hx,zero_mul,zero_add] using
    lap_affine (ha x hx).contDiffAt (hb x hx).contDiffAt 1 (exp s) 0

end Flat
end Reduced
end Heat.Flows
