module

public import Heat.Flows.Symbol
public import Heat.Flows.HeatPoly
public import Heat.Flows.Bounds
public import Heat.Flows.Nine

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! A uniform spanning test for the polynomial witnesses. On a bounded
domain a single linear correction avoids every exceptional point. -/

namespace Quadratic

variable {f g : Scalar} {r s : ℝ} {B : Set Point}

lemma realize_quadratic (hf : OfDegreeTwo f r) (hg : OfDegreeTwo g s)
    (hr : ∀ p ∈ B, regular f g p) (hb : Bornology.IsBounded B)
    (U V W u v k : ℝ) (hne : u ≠ 0 ∨ v ≠ 0)
    (hl : ∀ p, laplacian (quadraticForm U V W 0 0 f g) p = u * f p + v * g p + k) :
    Realized f g B := by
  have hc (U V : ℝ) : Continuous (coeff U V 0 f g) :=
    ((continuous_const.mul hf.smooth.continuous).add
      (continuous_const.mul hg.smooth.continuous)).add continuous_const
  have hc' : Continuous (fun p => coeff U V 0 f g p * v - coeff V W 0 f g p * u) :=
    ((hc _ _).mul continuous_const).sub ((hc _ _).mul continuous_const)
  obtain ⟨d,hd⟩ := shift_nonvanishing hb hc'
  have hmn : ∃ M N : ℝ, M*v - N*u = d := by
    rcases hne with h|h
    · exact ⟨0,-d/u,by field_simp; ring⟩
    · exact ⟨d/v,0,by field_simp; ring⟩
  obtain ⟨M,N,hMN⟩ := hmn
  refine chain_witness hf hg hr (quadratic_smooth hf.smooth hg.smooth U V W M N)
    (basic_combination (h := fun x y => U*x^2+2*V*x*y+W*y^2+M*x+N*y))
    (u := u) (v := v) (k := k+M*r+N*s) ?_ ?_
  · intro p
    have h := hl p
    rw [quadratic_lap hf hg] at h ⊢
    unfold coeff at *
    linear_combination h
  intro p hp
  have hh := quadratic_first (hf.smooth.differentiable (by decide))
    (hg.smooth.differentiable (by decide)) U V W M N
  refine ⟨_,_,hh.grad p,?_⟩
  intro he
  apply hd _ hp
  unfold coeff at he ⊢
  linear_combination he - hMN

theorem Q.realized (a b : ℝ) (hr : ∀ p ∈ B, regular (Q.x a) (Q.y b) p)
    (hb : Bornology.IsBounded B) : Realized (Q.x a) (Q.y b) B := by
  apply realize_quadratic (Q.x_data a) (Q.y_data b) hr hb 0 (1/2) 0 2 2 (8*a*b)
    (Or.inl (by norm_num))
  intro p
  rw [quadratic_lap (Q.x_data a) (Q.y_data b),Q.gr]
  simp only [coeff,Matrix.cons_val]
  ring

lemma radial_realized (hf : OfDegreeTwo f r) (hg : OfDegreeTwo g s)
    (hr : ∀ p ∈ B, regular f g p)
    (h : ∀ p, gram f g p 0 = 4*f p) (hne : 8+2*r ≠ 0) :
    Realized f g B := by
  refine chain_witness hf hg hr (quadratic_smooth hf.smooth hg.smooth 1 0 0 0 1)
    (basic_combination (h := fun x y => 1*x^2+2*0*x*y+0*y^2+0*x+1*y))
    (u := 8+2*r) (v := 0) (k := s) ?_ ?_
  · intro p
    rw [quadratic_lap hf hg,h p]
    unfold coeff
    ring
  intro p _
  refine ⟨_,_,(quadratic_first (hf.smooth.differentiable (by decide))
    (hg.smooth.differentiable (by decide)) 1 0 0 0 1).grad p,?_⟩
  intro h
  apply hne
  unfold coeff at h
  linear_combination -h

theorem J.realized (a : ℝ) (hr : ∀ p ∈ B, regular J.r (J.h a) p) :
    Realized J.r (J.h a) B := by
  apply radial_realized J.r_data (J.h_data a) hr _ (by norm_num)
  intro p
  rw [J.gr]
  rfl

theorem RealC.realized {u v a b : ℝ} (hu : u^2+v^2=1) (ha : a^2+b^2=1) (d e : ℝ)
    (hr : ∀ p ∈ B, regular (RealC.x u v d) (RealC.x a b e) p) :
    Realized (RealC.x u v d) (RealC.x a b e) B := by
  apply radial_realized (RealC.x_data _ _ _ hu) (RealC.x_data _ _ _ ha) hr _ (by norm_num)
  intro p
  rw [RealC.gr hu ha]
  rfl

theorem S.realized (a : ℝ) (hr : ∀ p ∈ B, regular (S.x a) S.y p) :
    Realized (S.x a) S.y B := by
  have hf := S.x_data a
  have hg := S.y_data
  refine chain_witness hf hg hr (quadratic_smooth hf.smooth hg.smooth 1 1 1 0 1)
    (basic_combination (h := fun x y => 1*x^2+2*1*x*y+1*y^2+0*x+1*y))
    (u := 20) (v := 20) (k := 8*a^2+4) ?_ ?_
  · intro p
    rw [quadratic_lap hf hg,S.gr]
    simp only [Matrix.cons_val,coeff]
    ring
  intro p _
  refine ⟨_,_,(quadratic_first (hf.smooth.differentiable (by decide))
    (hg.smooth.differentiable (by decide)) 1 1 1 0 1).grad p,?_⟩
  unfold coeff
  intro he
  linarith

theorem ComplexC.realized {u v : ℝ} (hu : u^2-v^2=1) (d e : ℝ)
    (hr : ∀ p ∈ B, regular (ComplexC.x u v d e) (ComplexC.y u v d e) p)
    (hb : Bornology.IsBounded B) :
    Realized (ComplexC.x u v d e) (ComplexC.y u v d e) B := by
  have hf := ComplexC.x_data _ _ d e hu
  have hg := ComplexC.y_data u v d e
  apply realize_quadratic hf hg hr hb 1 0 (-1) 16 0 0 (Or.inl (by norm_num))
  intro p
  rw [quadratic_lap hf hg,ComplexC.gr hu]
  simp only [coeff,Matrix.cons_val]
  ring

end Quadratic
end Heat.Flows
