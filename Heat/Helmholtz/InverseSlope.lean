module

public import Heat.Helmholtz.InverseGain

@[expose] public section

/-! Division in the regular gradient frame transfers the normal gain to both graph slopes. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {n : ℕ} {f g : germs p}

lemma cross_small {U : Fin 3 → germs p} (h : ∀ i, U i ∈ vanish p n)
    (V : Fin 3 → germs p) (j : Fin 3) : (U ⨯₃ V) j ∈ vanish p n := by
  fin_cases j <;> simp only [cross_apply] <;>
    exact (vanish p n).sub_mem ((vanish p n).mul_mem_right _ (h _))
      ((vanish p n).mul_mem_right _ (h _))

lemma Sheet.component (s : Sheet G) : ∃ i, evaluate p (Conic.tangent G i) ≠ 0 := by
  by_contra! hh
  have he : axisC G = 0 := by
    funext i
    simp [axisC,vec,ev,hh]
  exact s.regular (by rw [he,zero_dotProduct])

lemma Sheet.solve (s : Sheet G)
    (h : ∀ i, (f • Line.grad (G 0) + g • Line.grad (G 1)) i ∈ vanish p n) :
    f ∈ vanish p n ∧ g ∈ vanish p n := by
  obtain ⟨j,hj⟩ := s.component
  obtain ⟨k,hk⟩ := inverse_of_value hj
  have h₀ := cross_small h (Line.grad (G 1)) j
  have h₁ := cross_small h (Line.grad (G 0)) j
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    cross_self,smul_zero,add_zero,Pi.smul_apply,smul_eq_mul] at h₀
  rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    cross_self,smul_zero,zero_add,←cross_anticomm,Pi.smul_apply,smul_eq_mul,Pi.neg_apply,mul_neg] at h₁
  have hp := (vanish p n).mul_mem_left k h₀
  have hq := (vanish p n).mul_mem_left k (neg_mem_iff.mp h₁)
  unfold Conic.tangent at hk
  rw [mul_left_comm,hk,mul_one] at hp
  rw [mul_left_comm,hk,mul_one] at hq
  exact ⟨hp,hq⟩

lemma Valid.slopes (h : Valid s) (t : Sheet H) (hn : 12 ≤ n) (hh : Layer n (H-G))
    (ht : Tests (n+1) (Conic.roots G) (pairing (n+1) (H-G))) :
    t.m - s.m ∈ vanish p n ∧ t.l - s.l ∈ vanish p n := by
  apply t.solve
  intro i
  have he := lower (h.contact hn hh ht) (axis i)
  have hi := (vanish p n).add_mem he ((vanish p n).add_mem
    ((vanish p n).mul_mem_left (diff (axis i) s.m) (hh.van 0))
    ((vanish p n).mul_mem_left (diff (axis i) s.l) (hh.van 1)))
  have hm : diff (axis i) (G 2) = s.m * diff (axis i) (G 0) + s.l * diff (axis i) (G 1) :=
    congrFun s.graph i
  have hl : diff (axis i) (H 2) = t.m * diff (axis i) (H 0) + t.l * diff (axis i) (H 1) :=
    congrFun t.graph i
  convert hi using 1
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Line.grad,diff_sub,diff_add,
    diff_mul,hm,hl]
  ring

end Heat.Helmholtz.Invertible
