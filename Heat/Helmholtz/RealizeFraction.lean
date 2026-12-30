module

public import Heat.Helmholtz.RealizeChart

@[expose] public section

/-! Clear the reciprocal coordinates to obtain polynomial tests directly on the 87 real entries. -/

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

variable {K : Type} {L : SystemN K} {u : K → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : K → ℝ}

def Domain (L : SystemN K) (y : K → ℝ) := ∀ i j, applyAt y (L.den i j) ≠ 0

lemma Solution.domain {t : K → germs o} (h : Solution L o y t) : Domain L y := by
  intro i j
  have he := ((h.den i j).map (Line.evaluate o)).ne_zero
  rw [map_applyAt,show Line.evaluate o ∘ t = y from funext h.value] at he
  exact he

def Fraction (L : SystemN K) (F : (K → ℝ) → ℝ) :=
  ∃ d n : Poly K, ∀ y, Domain L y → applyAt y d ≠ 0 ∧ applyAt y d * F y = applyAt y n

lemma coordinate (L : SystemN K) (j : Augment K) : Fraction L (fun y => extend L y j) := by
  rcases j with j|⟨i,j⟩
  · exact ⟨1,MvPolynomial.X j,fun y _ => by simp [extend]⟩
  refine ⟨L.den i j,1,fun y hy => ⟨hy i j,?_⟩⟩
  rw [map_one]
  exact Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr (hy i j))

lemma fraction (L : SystemN K) (q : Poly (Augment K)) :
    Fraction L (fun y => applyAt (extend L y) q) := by
  induction q using MvPolynomial.induction_on with
  | C n => exact ⟨1,MvPolynomial.C n,fun y _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨d,n,h⟩ := hf
    obtain ⟨e,m,k⟩ := hg
    refine ⟨d*e,n*e+d*m,fun y hy => ?_⟩
    obtain ⟨hd,hn⟩ := h y hy
    obtain ⟨he,hm⟩ := k y hy
    simp only [map_add,map_mul]
    exact ⟨mul_ne_zero hd he,by linear_combination applyAt y e * hn + applyAt y d * hm⟩
  | mul_X f j hf =>
    obtain ⟨d,n,h⟩ := hf
    obtain ⟨e,m,k⟩ := coordinate L j
    refine ⟨d*e,n*m,fun y hy => ?_⟩
    obtain ⟨hd,hn⟩ := h y hy
    obtain ⟨he,hm⟩ := k y hy
    simp only [map_mul,applyAt_X]
    exact ⟨mul_ne_zero hd he,by rw [mul_mul_mul_comm,hn,hm]⟩

lemma clear (L : SystemN K) (P : Finset (Poly (Augment K))) :
    ∃ Q : Finset (Poly K), ∀ y, Domain L y →
      ((∀ q ∈ P, applyAt (extend L y) q = 0) ↔ ∀ q ∈ Q, applyAt y q = 0) := by
  classical
  have hh := fraction L
  unfold Fraction at hh
  choose d n hn using hh
  refine ⟨P.image n,fun y hy => ?_⟩
  rw [Finset.forall_mem_image]
  exact forall_congr' fun q => forall_congr' fun _ => by
    rw [←(hn q y hy).2,mul_eq_zero,or_iff_right (hn q y hy).1]

end Realize

end Heat.Helmholtz.Rational
