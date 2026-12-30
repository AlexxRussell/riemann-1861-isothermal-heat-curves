module

public import Heat.Helmholtz.InverseJet

@[expose] public section

/-! Differentiation along the fibre, after applying the symbol in a selected root direction. -/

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


def fibre (V : Fin 3 → germs p) (f : germs p) := V ⬝ᵥ Line.grad f

lemma fibre_sub (V : Fin 3 → germs p) (f g : germs p) :
    fibre V (f-g) = fibre V f - fibre V g := by
  simp only [fibre,Line.grad, dotProduct,diff_sub,mul_sub,Finset.sum_sub_distrib]

lemma fibre_small (V : Fin 3 → germs p) (h : f ∈ vanish p (n+1)) :
    fibre V f ∈ vanish p n := by
  unfold fibre dotProduct Line.grad
  apply (vanish p n).sum_mem
  exact fun i _ => (vanish p n).mul_mem_left _ (lower h (axis i))

lemma fibre_jet (V : Fin 3 → germs p) (w : GA p) (h : f ∈ vanish p (n+k)) :
    tr p n (jet k (fibre V f) w) =
      ∑ i, tr p n (lift p (V i)) * tr p n (jet k (diff (axis i) f) w) := by
  rw [fibre,dotProduct,jet_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact jet_mul w _ (fun j hj => lower (restrict h (show n+j+1 ≤ n+k by omega)) _)

lemma fibre_deriv (V : Fin 3 → germs p) (w : GA p) (h : f ∈ vanish p (n+k)) :
    tr p n (jet k (fibre V f) w) =
      ∑ i, tr p n (lift p (V i)) * tr p n (cd (axis i) (jet k f w)) := by
  rw [fibre_jet V w h]
  simp only [jet_move w _ h]

lemma vanish_first (h : f ∈ vanish p (n+k)) :
    ∀ j < k, fibre (Conic.tangent G) f ∈ vanish p (n+j) :=
  fun j hj => fibre_small _ (restrict h (by omega))

lemma principal (w : GA p) (V : Fin 3 → germs p)
    (hm : m ∈ vanish p (n+k)) (hl : l ∈ vanish p (n+k))
    (he : u * jet k l w - v * jet k m w ∈ cvanish p (n+1)) :
    tr p n u * tr p n (jet k (fibre V l) w) =
      tr p n v * tr p n (jet k (fibre V m) w) := by
  rw [fibre_deriv _ _ hm,fibre_deriv _ _ hl,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hh := tr_zero.mpr (cd_small he (axis i))
  rw [map_sub,cd_mul,cd_mul,map_sub,map_add,map_add,map_mul,map_mul,map_mul,map_mul,
    jet_zero w hm,jet_zero w hl,mul_zero,mul_zero,zero_add,zero_add,sub_eq_zero] at hh
  rw [mul_left_comm,hh,mul_left_comm]

lemma fibre_left (s : Sheet G) (t : Sheet H) :
    fibre (Conic.tangent G) (t.m-s.m) =
      t.u * fibre (Conic.tangent G) ((H-G) 0) +
      t.v * fibre (Conic.tangent G) ((H-G) 1) := by
  simp only [Pi.sub_apply,fibre_sub]
  simp only [fibre,t.left,s.left,add_dotProduct,smul_dotProduct,
    smul_eq_mul,Conic.tangent,dotProduct_comm (_ ⨯₃ _),dot_self_cross,dot_cross_self]
  ring

lemma fibre_right (s : Sheet G) (t : Sheet H) :
    fibre (Conic.tangent G) (t.l-s.l) =
      t.v * fibre (Conic.tangent G) ((H-G) 0) +
      t.r * fibre (Conic.tangent G) ((H-G) 1) := by
  simp only [Pi.sub_apply,fibre_sub]
  simp only [fibre,t.right,s.right,add_dotProduct,smul_dotProduct,
    smul_eq_mul,Conic.tangent,dotProduct_comm (_ ⨯₃ _),dot_self_cross,dot_cross_self]
  ring

end Heat.Helmholtz.Invertible
