module

public import Heat.Helmholtz.InverseWalk

@[expose] public section

/-! The selected-root equation becomes a purely tangential test, independently of the multiplicity of the root. -/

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


def coeffA (s : Sheet G) (t : Sheet H) (w : GA p) :=
  jet 1 s.m w * lift p t.v - jet 1 s.l w * lift p t.u

def coeffB (s : Sheet G) (t : Sheet H) (w : GA p) :=
  jet 1 s.m w * lift p t.r - jet 1 s.l w * lift p t.v

def coefficient (s : Sheet G) (t : Sheet H) (w : GA p) (H' : Fin 3 → germs p) :=
  coeffA s t w * jet 3 (fibre (Conic.tangent G) (H' 0)) w +
  coeffB s t w * jet 3 (fibre (Conic.tangent G) (H' 1)) w

lemma Root.coefficient_small (h : Root s.m s.l z u) (h' : Root t.m t.l z v)
    (hn : (bend s.m s.l).map (read p) ≠ 0)
    (hm : t.m-s.m ∈ vanish p (n+3)) (hl : t.l-s.l ∈ vanish p (n+3))
    (hh : Layer (n+3) (H-G)) : coefficient s t u (H-G) ∈ cvanish p n := by
  have he := principal u (Conic.tangent G) hm hl (h.high h' hn hm hl)
  have ha := vanish_first (G := G) (n := n) (k := 3) (hh.van 0)
  have hb := vanish_first (G := G) (n := n) (k := 3) (hh.van 1)
  rw [fibre_left,fibre_right,jet_add,jet_add,map_add,map_add,jet_mul u t.u ha,
    jet_mul u t.v hb,jet_mul u t.v ha,jet_mul u t.r hb] at he
  rw [←tr_zero]
  simp only [coefficient,coeffA,coeffB,map_add,map_mul,map_sub]
  linear_combination he

lemma match_coeff {u v u' v' : germs p} (s : Sheet G)
    (h : Line.grad f = u • Line.grad (G 0) + v • Line.grad (G 1))
    (k : Line.grad g = u' • Line.grad (H 0) + v' • Line.grad (H 1))
    (ht : g-f ∈ vanish p 1) (hh : ∀ i, (H-G) i ∈ vanish p 1) :
    ev u' = ev u ∧ ev v' = ev v := by
  have ha : u'-u ∈ vanish p 0 ∧ v'-v ∈ vanish p 0 := by
    apply s.solve
    intro i
    have he := (vanish p 0).sub_mem (lower ht (axis i)) ((vanish p 0).add_mem
      ((vanish p 0).mul_mem_left u' (lower (hh 0) (axis i)))
      ((vanish p 0).mul_mem_left v' (lower (hh 1) (axis i))))
    convert he using 1
    simp only [Pi.sub_apply,diff_sub]
    change ((u'-u) • Line.grad (G 0) + (v'-v) • Line.grad (G 1)) i =
      Line.grad g i - Line.grad f i -
      (u' * (Line.grad (H 0) i-Line.grad (G 0) i) + v' * (Line.grad (H 1) i-Line.grad (G 1) i))
    rw [h,k]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [zero_jet,zero_jet,map_sub,map_sub,sub_eq_zero,sub_eq_zero] at ha
  exact ⟨congrArg Complex.ofReal ha.1,congrArg Complex.ofReal ha.2⟩

lemma read_coefficient (s : Sheet G) (t : Sheet H) (w : GA p)
    (hm : t.m-s.m ∈ vanish p 1) (hl : t.l-s.l ∈ vanish p 1)
    (hh : ∀ i, (H-G) i ∈ vanish p 1) :
    let d := ev s.u * ev s.r - ev s.v ^ 2
    let V := direction (some (read p w))
    read p (coeffA s t w) = d * (-J V 1 (G 1)) ∧
    read p (coeffB s t w) = d * J V 1 (G 0) := by
  obtain ⟨a,b⟩ := match_coeff s s.left t.left hm hh
  obtain ⟨_,c⟩ := match_coeff s s.right t.right hl hh
  simp only [coeffA,coeffB,map_sub,map_mul,ScalarJet.read_lift,read_jet,s.m_first,s.l_first,a,b,c]
  constructor <;> ring

end Heat.Helmholtz.Invertible
