module

public import Heat.Flows.ConnectionCoeffs

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection

variable {L : Pair Family} {A : Pair (Poly p)} {H : Second Family} {B : Second (Poly p)}


lemma act_unit (v : Labels) (T : GermTable p) (i : Fin 4) :
    act v T (unitRow (Poly p) i) = T i := by
  funext j
  have hz : D v (unitRow (Poly p) i j) = 0 := by
    by_cases h : j = i
    · subst j
      simp [unitRow]
    simp [unitRow,h]
  rw [act,hz,zero_add,Finset.sum_eq_single i]
  · rw [unitRow,Pi.single_eq_same,one_mul]
  · intro l _ hl
    rw [unitRow,Pi.single_eq_of_ne hl,zero_mul]
  simp

lemma act_last (v : Labels) (a b c u r : GermRow p) :
    act v ![a,b,c,u] r = act v ![a,b,c,0] r + r 3 • u := by
  funext j
  simp only [act,Fin.sum_univ_four,Matrix.cons_val,Pi.add_apply,Pi.zero_apply,
    Pi.smul_apply,smul_eq_mul,mul_zero,add_zero,add_assoc]

namespace Second

lemma flat (B : Second (Poly p)) (k : Poly p) (hk : k * B.det = 1)
    (i : Fin 4) (hi : i ≠ 3) :
    curvature (B.horizontal act k) (B.vertical act k) i = 0 := by
  obtain ⟨ha,hb⟩ := B.solve act k hk
  unfold a b m at ha
  unfold a c n at hb
  rw [curvature,sub_eq_zero]
  fin_cases i
  · change act e₁ _ (unitRow _ 2) = act e₂ _ (unitRow _ 1)
    rw [act_unit,act_unit]
    rfl
  · change act e₁ (B.first (B.u act k)) B.xy = act e₂ (B.second (B.w act k)) B.xx
    unfold first second at ha ⊢
    rw [act_last,act_last e₂]
    linear_combination (norm := module) -ha
  · change act e₁ (B.first (B.u act k)) B.yy = act e₂ (B.second (B.w act k)) B.xy
    unfold first second at hb ⊢
    rw [act_last,act_last e₂]
    linear_combination (norm := module) -hb
  exact (hi rfl).elim

end Second

lemma Represents.exactRows (h : Represents p L A) (hh : A.Good) (i : Fin 4) (hi : i ≠ 3) :
    point (obstruction (L.hess.horizontal move L.k) (L.hess.vertical move L.k) i) p = 0 := by
  funext j
  have he := (obstruct h.horizontal h.vertical i j).mark
  rw [A.hess.flat A.k (by rw [A.det]; exact hh) i hi,Pi.zero_apply,map_zero] at he
  exact he.symm


end Connection
end Field
end Spectral
end Heat.Flows
