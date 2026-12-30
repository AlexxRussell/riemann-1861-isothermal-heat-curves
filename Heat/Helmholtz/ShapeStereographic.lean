module

public import Heat.Helmholtz.ShapeChart

@[expose] public section

/-! Normalizing a null vector by its nonzero homogeneous coordinate. -/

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

variable {ι : Q p}

lemma orientation_exists (hn : value L ≠ 0) (hz : L ⬝ᵥ L = 0) :
    ∃ ι : Q p, Orientation ι ∧ IsUnit (L 0 - ι*L 1) := by
  by_cases he : ev p (L 0 - imag p*L 1) = 0
  · refine ⟨-imag p,Or.inr rfl,unit ?_⟩
    intro he'
    rw [map_sub,map_mul,ev_imag] at he
    rw [map_sub,map_mul,map_neg,ev_imag] at he'
    have hr : ev p (L 0) = 0 := by linear_combination he/2 + he'/2
    have hi : ev p (L 1) = 0 := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      rw [mul_zero]
      linear_combination -he/2 + he'/2
    have hl := congrArg (ev p) hz
    simp only [dotProduct,Fin.sum_univ_three,map_add,map_mul,map_zero,hr,hi,zero_mul,zero_add] at hl
    apply hn
    funext i
    fin_cases i
    · exact hr
    · exact hi
    exact mul_self_eq_zero.mp hl
  exact ⟨imag p,Or.inl rfl,unit he⟩

lemma Orientation.chart (h : Orientation ι) (hn : L ⬝ᵥ L = 0) (hk : k*(L 0 - ι*L 1) = 1) :
    ruling ι (k*L 2) = (2*k) • L := by
  simp only [dotProduct,Fin.sum_univ_three] at hn
  have hs : (k*L 2)^2 = -k*(L 0 + ι*L 1) := by
    linear_combination k^2*hn - k*(L 0 + ι*L 1)*hk - k^2*L 1^2*h.sq
  funext i
  fin_cases i <;> simp [ruling,smul_eq_mul]
  · rw [hs]
    linear_combination -hk
  · rw [hs]
    linear_combination -ι*hk - 2*k*L 1*h.sq
  ring

lemma choose_ruling (hn : value L ≠ 0) (hz : L ⬝ᵥ L = 0) :
    ∃ ι z k : Q p, Orientation ι ∧ IsUnit k ∧ ruling ι z = k • L := by
  obtain ⟨ι,hι,hu⟩ := orientation_exists hn hz
  obtain ⟨k,hk⟩ := hu.exists_left_inv
  have hv := isUnit_of_mul_isUnit_left (show IsUnit (k*(L 0 - ι*L 1)) from hk.symm ▸ isUnit_one)
  exact ⟨ι,k*L 2,2*k,hι,(two p).mul hv,hι.chart hz hk⟩

end Heat.Helmholtz.Elliptic
