module

public import Heat.Helmholtz.InverseRootJet

@[expose] public section

/-! Directional jet calculus modulo the spatial filtration. Differentiating the selected direction only produces lower order terms. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (c_parts lift_small c_lower c_zero c_divide c_product c_eval implicit critical)
variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {t : Sheet H}
  {f g m l a b : germs p} {n k d : ℕ} {A B : Bin p} {u v w : GA p} {z : ℂ}


lemma cd_small (hu : u ∈ cvanish p (n+1)) (X : Point) :
    cd X u ∈ cvanish p n :=
  ⟨lower (c_parts.mp hu).1 _,lower (c_parts.mp hu).2 _⟩

lemma cd_mul (X : Point) (u v : GA p) :
    cd X (u*v) = cd X u * v + u * cd X v := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm v]

lemma jet_zero (w : GA p) (h : f ∈ vanish p (n+k)) :
    tr p n (jet k f w) = 0 := by
  rw [jet,tr_eval,col_zero h,Polynomial.eval_zero]

lemma jet_add (k : ℕ) (a b : germs p) (w : GA p) :
    jet k (a+b) w = jet k a w + jet k b w := by
  have he := jet_sub k (a+b) b w
  rw [add_sub_cancel_right,eq_sub_iff_add_eq] at he
  exact he.symm

lemma jet_sum {ι : Type*} [Fintype ι] (k : ℕ) (f : ι → germs p) (w : GA p) :
    jet k (∑ i, f i) w = ∑ i, jet k (f i) w := by
  classical
  suffices ∀ S : Finset ι, jet k (∑ i ∈ S, f i) w = ∑ i ∈ S, jet k (f i) w from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; simpa using jet_sub k (0:germs p) 0 w
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,jet_add,ih]

lemma jet_next (k : ℕ) (f : germs p) (w : GA p) :
    jet (k+1) f w = ∑ i, jet k (diff (axis i) f) w * (qcoord p i).eval w := by
  rw [jet,column]
  change evalRingHom w (∑ i, column k (diff (axis i) f) * qcoord p i) = _
  simp only [map_sum,coe_evalRingHom,eval_mul,jet]

lemma jet_move (w : GA p) (X : Point) (h : f ∈ vanish p (n+k)) :
    tr p n (cd X (jet k f w)) = tr p n (jet k (diff X f) w) := by
  induction k generalizing f with
  | zero => simp only [jet,column,eval_C,cd_lift]
  | succ k ih =>
    rw [jet_next,jet_next,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [cd_mul,map_add,map_mul,map_mul,map_mul,ih (lower h _),comm X,jet_zero w (lower h _),
      zero_mul,add_zero]

lemma jet_mul (w : GA p) (f : germs p) (h : ∀ j < k, g ∈ vanish p (n+j)) :
    tr p n (jet k (f*g) w) = tr p n (lift p f) * tr p n (jet k g w) := by
  induction k generalizing g with
  | zero => simp only [jet,column,eval_C,eval_mul,map_mul]
  | succ k ih =>
    rw [jet_next,jet_next,map_sum,map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hg : ∀ j < k, diff (axis i) g ∈ vanish p (n+j) :=
      fun j hj => lower (h (j+1) (by omega)) _
    rw [diff_mul,jet_add,map_mul,map_add,jet_zero w
      ((vanish p (n+k)).mul_mem_left _ (h k (by omega))),zero_add,ih hg,map_mul,mul_assoc]

end Heat.Helmholtz.Invertible
