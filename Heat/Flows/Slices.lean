module

public import Heat.Flows.PlaneCubic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

def planeForm (sq : Bool) : Form :=
  form (if sq then 1 else 0) 0 0 0 0 0 (if sq then 0 else 1/2) 0 0

lemma plane_value (sq : Bool) : (planeForm sq).value = P.first sq := by
  rw [planeForm,form_poly]
  funext p
  cases sq <;> simp [poly,P.first,P.axis,P.squared]

variable {sq : Bool} {a b c e f u v w : ℝ}
def Slices (sq : Bool) (a b c e f u v w : ℝ) :=
  Test (P.first sq) (poly a b c 0 e f u v w)

lemma Slices.system (h : Slices sq a b c e f u v w) : PlaneTest b c e f v w := by
  unfold Slices at h
  rw [← plane_value,← form_poly] at h
  intro y z
  let s : ℝ := if sq then 1 else 0
  let t : ℝ := if sq then 0 else 1/2
  have hu : (planeForm sq).U ![1,y,z] = ![s+t,0,0] := by
    simp only [Form.U,planeForm,form,table_mul]
    apply three_coords <;> simp [s,t]
  have hv : (form a b c 0 e f u v w).U ![1,y,z] =
      ![a+b*y+c*z+u,b+e*y+v,c+f*z+w] := by
    simp only [Form.U,form,table_mul]
    apply three_coords <;> simp
  have he := congrFun (Form.line_identity h ![1,y,z]) 0
  rw [hu,hv] at he
  have hs : (planeForm sq).A = table s 0 0 0 0 0 := rfl
  have ht : (form a b c 0 e f u v w).A = table a b c 0 e f := rfl
  rw [hs,ht,plane_entry,Pi.zero_apply] at he
  have hn : s+t ≠ 0 := by cases sq <;> norm_num [s,t]
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero 4 hn)

lemma Slices.independent (h : Slices sq a b c e f u v w) (l r : ℝ)
    (hb : b*l+c*r = 0) (he : e*l = 0) (hf : f*r = 0) (hv : v*l+w*r = 0) :
    l = 0 ∧ r = 0 := by
  unfold Slices at h
  rw [← plane_value,← form_poly] at h
  have hh := Form.no_common _ _ h (z := ![0,l,r])
    (by simp only [planeForm,form,table_mul]; apply three_coords <;> simp)
    (by simp only [form,table_mul]; apply three_coords <;> simp [hb,he,hf])
    (by simp only [planeForm,form,dot₃]; simp)
    (by simp only [form,dot₃]; simp [hv])
  exact ⟨congrFun hh 1,congrFun hh 2⟩


theorem Slices.no_flat (h : Slices sq a b c 0 0 u v w) : False := by
  have h₀ := plane_flat h.system
  have h₁ := h.independent c (-b) (by ring) (by simp) (by simp) (by linarith)
  have hc := h₁.1
  have hb := neg_eq_zero.mp h₁.2
  subst b c
  have h₂ := h.independent w (-v) (by simp) (by simp) (by simp) (by ring)
  have hw := h₂.1
  subst w
  have h₃ := h.independent 0 1 (by simp) (by simp) (by simp) (by simp)
  exact one_ne_zero h₃.2

lemma Slices.parabola (h : Slices sq a b c e 0 u v w) (he : e ≠ 0) :
    b = 0 ∧ c = 0 ∧ w ≠ 0 := by
  obtain ⟨hc,hb⟩ := plane_single h.system he
  have hw : w ≠ 0 := by
    intro hw
    have hh := h.independent 0 1 (by simp [hc]) (by simp) (by simp) (by simp [hw])
    exact one_ne_zero hh.2
  exact ⟨hb.resolve_right hw,hc,hw⟩


lemma poly_grad (a b c d e f u v w : ℝ) (p : Point) :
    gradient (poly a b c d e f u v w) p =
      (2:ℝ) • (![a*p 0+b*p 1+c*p 2+u,b*p 0+e*p 1+d*p 2+v,
        c*p 0+d*p 1+f*p 2+w] : Point) := by
  rw [←form_poly,Form.grad,Form.U,form]
  simp only [table_mul]
  congr 1
  apply three_coords <;> simp

lemma first_grad (sq : Bool) (x : Point) :
    gradient (P.first sq) x = ![P.slope sq x,0,0] := by
  rw [P.first_grad sq P.axis,P.daxis.grad,zero_smul,add_zero]
  apply three_coords <;> simp

lemma Slices.no_circle (h : Slices sq a 0 0 e e u v w) : False := by
  obtain ⟨B,h⟩ := h
  have hd (x) (hx : x ∈ B) : P.slope sq x ≠ 0 := by
    intro hz
    have hg : gradient (P.first sq) x = 0 := by
      rw [first_grad,hz]
      apply three_coords <;> rfl
    apply h.submersion _ hx
    rw [hg,map_zero,LinearMap.zero_apply]
  obtain ⟨x,hx,y,hy,hne⟩ := h.varies
  have he := P.axis_eq h.convex.isPreconnected hd hy.1 hx hy.2.1
  have hh := hy.2.2
  apply hne
  have hs : P.slope sq y = P.slope sq x := by simp only [P.slope,he]
  simp only [poly,he,zero_mul,add_zero,mul_zero] at hh
  rw [gram,gram,first_grad,first_grad,hs,poly_grad,poly_grad]
  apply three_coords <;> simp only [dot₃,Matrix.cons_val,Pi.smul_apply,smul_eq_mul,he,
    zero_mul,zero_add,add_zero,mul_zero]
  linear_combination 4*e*hh

def flipYZ : Motion := ⟨!![1,0,0;0,0,1;0,1,0],0,by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_three]⟩

lemma flipYZ_act (p : Point) : flipYZ.act p = ![p 0,p 2,p 1] := by
  simp only [flipYZ,Motion.act,add_zero]
  apply three_coords <;>
    simp only [mulVec,dot₃,Matrix.of_apply,Matrix.cons_val,zero_mul,one_mul,zero_add,add_zero]

lemma flip_slices (sq : Bool) (a b c e f u v w : ℝ) :
    Move (P.first sq) (poly a b c 0 e f u v w) (P.first sq) (poly a c b 0 f e u w v) := by
  apply Move.source flipYZ
  · intro p
    cases sq <;> rw [flipYZ_act] <;> rfl
  intro p
  rw [flipYZ_act]
  simp only [poly,Matrix.cons_val]
  ring

end Quadratic.Axis
end Heat.Flows
