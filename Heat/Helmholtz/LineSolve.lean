module

public import Heat.Helmholtz.LineFactor

@[expose] public section

/-! The two independent rows determine the first two modes, and the value row determines the third. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber

variable {p u v t : Point} {q : ℝ} {n : ℕ} {a b : germs p}
  {H V : Fin 3 → germs p}

def row (a b : germs p) : Fin 3 → germs p := ![-a,-b,1]

def transverse (u v : Point) (a b : germs p) :=
  ell u v a * square u v b - ell u v b * square u v a ≠ 0

lemma solve_pair {a b c d x y : ℂ}
    (h : a*d-b*c ≠ 0) (h₁ : -a*x + -b*y = 0) (h₂ : -c*x + -d*y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply mul_left_cancel₀ h
    linear_combination -d*h₁ + b*h₂
  apply mul_left_cancel₀ h
  linear_combination c*h₁ - a*h₂

lemma solve (hp : transverse u v a b)
    (h₀ : signal u v (ev ∘ row a b) n H = 0)
    (h₁ : signal u v (ell u v ∘ row a b) n H = 0)
    (h₂ : signal u v (square u v ∘ row a b) n H = 0) :
    ∀ i, sig u v n (H i) = 0 := by
  have hone (w : Point) : diff w (1 : germs p) = 0 := by
    simpa only [map_one] using diff_const (p := p) w 1
  have hn (f : germs p) : ell u v (-f) = -ell u v f := by
    simp [ell,ev,add_comm]
  have hs (f : germs p) : square u v (-f) = -square u v f := by
    simp [square,hn,add_comm]
  have hl : ell u v (1 : germs p) = 0 := by simp [ell,hone,ev]
  have hh : square u v (1 : germs p) = 0 := by simp [square,hone,ell,ev]
  simp only [signal,Fin.sum_univ_three,Function.comp_apply,row,Matrix.cons_val,hn,hs,hl,hh,
    zero_mul,add_zero] at h₁ h₂
  obtain ⟨hx,hy⟩ := solve_pair hp h₁ h₂
  intro i
  fin_cases i
  · exact hx
  · exact hy
  simpa [signal,Fin.sum_univ_three,row,hx,hy,ev] using h₀

theorem raise_order (h : Scaled u v t q) (hd : Data t (n+3) H)
    (ht : E₀ (tensor (row a b) V) H ∈ vanish p (n+3))
    (he : E₁ (tensor (row a b) V) H ∈ vanish p (n+2))
    (hf : E₂ (tensor (row a b) V) H ∈ vanish p (n+1))
    (hv : along u v (ev ∘ V) ≠ 0) (hp : transverse u v a b) :
    ∀ i, H i ∈ vanish p (n+4) := by
  obtain ⟨h₀,h₁,h₂⟩ := remove_tangent h hd ht he hf hv
  exact fun i => complete h (hd.harmonic i) (hd.van i) (hd.tan i) (solve hp h₀ h₁ h₂ i)

end Heat.Helmholtz.Line
