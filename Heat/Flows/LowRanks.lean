module

public import Heat.Flows.Modes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Parallel

def height (p : Point) := p 2
def exponential (p : Point) := exp (p 2)
def transverse (p : Point) := exp (2 * p 0)

lemma dz : Partials height (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  unfold height
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma de : Partials exponential (fun _ => 0) (fun _ => 0) exponential := by
  unfold exponential
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma dt : Partials transverse (fun p => 2 * transverse p) (fun _ => 0) (fun _ => 0) := by
  unfold transverse
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

theorem height_mode : Eigen height 0 := by
  exact ⟨by unfold height; fun_prop,fun p => by simp [dz.lap,coordinate]⟩

theorem exponential_mode : Eigen exponential 1 := by
  refine ⟨by unfold exponential; fun_prop,fun p => ?_⟩
  rw [de.lap,de.dz]
  simp [coordinate]

theorem transverse_mode : Eigen transverse 4 := by
  refine ⟨by unfold transverse; fun_prop,fun p => ?_⟩
  have h := dt.trace (x := p) (r := 4 * transverse p) (s := 0) (t := 0)
    (by apply coordinate_of_deriv; simp [Function.update,transverse]; compute_derivative)
    (by simp [coordinate]) (by simp [coordinate])
  simpa using h

theorem fixed_direction (p : Point) :
    gradient height p ⨯₃ gradient exponential p = 0 := by
  rw [dz.grad,de.grad,cross_apply]
  simp

theorem submersion (p : Point) : regular height transverse p := by
  intro h
  have he := congrFun h 1
  rw [dz.grad,dt.grad,cross_apply] at he
  simp [transverse,exp_ne_zero] at he

theorem class_two (B : Set Point) : Triple B height exponential transverse 0 1 4 := by
  refine ⟨by norm_num,height_mode.onSet B,exponential_mode.onSet B,transverse_mode.onSet B,?_⟩
  intro p _
  have h : planeRank height transverse exponential p := by
    apply plane_of_regular (submersion p) (r := exponential p) (s := 0)
    rw [dz.grad,de.grad]
    funext i
    fin_cases i <;> simp
  unfold planeRank at *
  rwa [Set.pair_comm (gradient exponential p)]

end Parallel

namespace Translation

def a (p : Point) := exp (p 0)
def b (p : Point) := exp (2 * p 1)
def c (p : Point) := a p * b p

lemma da : Partials a a (fun _ => 0) (fun _ => 0) := by
  unfold a
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma db : Partials b (fun _ => 0) (fun p => 2 * b p) (fun _ => 0) := by
  unfold b
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma dc : Partials c c (fun p => 2 * c p) (fun _ => 0) := by
  unfold c a b
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

theorem mode_a : Eigen a 1 := by
  refine ⟨by unfold a; fun_prop,fun p => ?_⟩
  rw [da.lap,da.dx]
  simp [coordinate]

theorem mode_b : Eigen b 4 := by
  refine ⟨by unfold b; fun_prop,fun p => ?_⟩
  have h := db.trace (x := p) (r := 0) (s := 4 * b p) (t := 0)
    (by simp [coordinate])
    (by apply coordinate_of_deriv; simp [Function.update,b]; compute_derivative)
    (by simp [coordinate])
  simpa using h

theorem mode_c : Eigen c 5 := by
  refine ⟨by unfold c a b; fun_prop,fun p => ?_⟩
  have h := dc.trace (x := p) (r := c p) (s := 4 * c p) (t := 0)
    (congrFun dc.dx p)
    (by apply coordinate_of_deriv; simp [Function.update,c,a,b]; compute_derivative)
    (by simp [coordinate])
  rw [h]
  ring

lemma regularity (p : Point) : regular a b p ∧ regular a c p ∧ regular b c p := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> have he := congrFun h 2 <;>
    simp [da.grad,db.grad,dc.grad,cross_apply,c,a,b,exp_ne_zero] at he

theorem class_three (B : Set Point) : Triple B a b c 1 4 5 := by
  refine ⟨by norm_num,mode_a.onSet B,mode_b.onSet B,mode_c.onSet B,fun p _ => ?_⟩
  apply plane_of_regular (regularity p).1 (r := b p) (s := a p)
  rw [da.grad,db.grad,dc.grad]
  funext i
  fin_cases i <;> simp [c] <;> ring

theorem rank_one (B : Set Point) (p : Point) :
    arcRank a b B p = 1 ∧ globalRank a b B p = 1 := by
  have h : globalRank a b B p = 1 := by
    apply rankOn_one
    rintro x ⟨_,h₁,h₂⟩ y ⟨_,h₃,h₄⟩
    rw [gram,gram,da.grad,da.grad,db.grad,db.grad,h₁,h₂,h₃,h₄]
  have hh := arcRank_le_globalRank a b B p
  rw [h] at hh
  exact ⟨le_antisymm hh (Nat.le_add_right _ _),h⟩

end Translation
end Heat.Flows
