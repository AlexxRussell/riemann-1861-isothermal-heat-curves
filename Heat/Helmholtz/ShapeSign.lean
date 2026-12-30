module

public import Heat.Helmholtz.ShapeRealAxis

@[expose] public section

/-! Decomposing a unit complex normal perpendicular to a fixed null line along that line and its real axis. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

variable {P R : V p} {α β γ : Q p}

lemma square_sign (h : f^2 = 1) : f = 1 ∨ f = -1 := by
  have he : (ev p f)^2 = 1 := by rw [←map_pow,h,map_one]
  have hz : (f-1)*(f+1)=0 := by linear_combination h
  rcases sq_eq_one_iff.mp he with he|he
  · have hu : IsUnit (f+1) := unit (by rw [map_add,map_one,he];norm_num)
    exact Or.inl (sub_eq_zero.mp (hu.mul_right_cancel (by rw [hz,zero_mul])))
  have hu : IsUnit (f-1) := unit (by rw [map_sub,map_one,he];norm_num)
  exact Or.inr (eq_neg_of_add_eq_zero_left (hu.mul_left_cancel (by rw [hz,mul_zero])))

lemma unit_split (hn : N ⬝ᵥ N = 1) (hl : L ⬝ᵥ L = 0) (hu : value L ≠ 0)
    (ha : A ⬝ᵥ A = 1) (ha' : A ⬝ᵥ L = 0) (ht : L ⬝ᵥ N = 0) :
    ∃ ε t : Q p, (ε = 1 ∨ ε = -1) ∧ N = ε • A + t • L := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hv : IsUnit (L ⬝ᵥ base p i) := by rw [dotProduct_comm,base_dot];exact unit hi
  have hh : L ⬝ᵥ A = 0 := (dotProduct_comm _ _).trans ha'
  let ε := N ⬝ᵥ A
  obtain ⟨t,he⟩ := null_multiple (A:=N - ε • A) hl hv hh ha
    (by rw [dotProduct_sub,dotProduct_smul,ht,hh,smul_zero,sub_zero])
    (by rw [sub_dotProduct,smul_dotProduct,ha,smul_eq_mul,mul_one,show ε = _ from rfl,sub_self])
  have he' : N = ε • A + t • L := by rw [← he,add_sub_cancel]
  refine ⟨ε,t,square_sign ?_,he'⟩
  rw [he'] at hn
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    ha,hl,ha',hh,mul_zero,mul_one,add_zero] at hn
  rw [sq,hn]

end Heat.Helmholtz.Elliptic
