module

public import Heat.Helmholtz.JetGlobal
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

/-! Complexification of spatial analytic germs, with evaluation at the seed and the induced jet filtration. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


abbrev GA (p : Point) := QuadraticAlgebra (germs p) (-1) 0

def lift (p : Point) : (germs p) →+* GA p := algebraMap _ _

def read (p : Point) : GA p →+* ℂ where
  toFun z := ⟨evaluate p z.re,evaluate p z.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by
    apply Complex.ext
    · exact map_one (evaluate p)
    exact map_zero (evaluate p)
  map_add' := by intro z w; apply Complex.ext <;> simp
  map_mul' := by intro z w; apply Complex.ext <;> simp; ring

variable {p : Point} {n m j : ℕ} {z w : GA p} {u : germs p}

@[simp] lemma lift_re (u : germs p) : (lift p u).re = u := rfl
@[simp] lemma lift_im (u : germs p) : (lift p u).im = 0 := rfl

@[simp] lemma read_re (z : GA p) : (read p z).re = evaluate p z.re := rfl
@[simp] lemma read_im (z : GA p) : (read p z).im = evaluate p z.im := rfl

@[simp] lemma read_lift (u : germs p) : read p (lift p u) = ev u := by
  apply Complex.ext <;> simp [ev]

@[simp] lemma read_star (z : GA p) : read p (star z) = star (read p z) := by
  apply Complex.ext <;> simp

def cvanish (p : Point) (n : ℕ) : Ideal (GA p) where
  carrier := {z | z.re ∈ vanish p n ∧ z.im ∈ vanish p n}
  zero_mem' := ⟨(vanish p n).zero_mem,(vanish p n).zero_mem⟩
  add_mem' := by
    rintro z w ⟨hr,hi⟩ ⟨hr',hi'⟩
    exact ⟨(vanish p n).add_mem hr hr',(vanish p n).add_mem hi hi'⟩
  smul_mem' := by
    rintro c z ⟨hr,hi⟩
    change (c*z).re ∈ vanish p n ∧ (c*z).im ∈ vanish p n
    rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero]
    exact ⟨(vanish p n).add_mem ((vanish p n).mul_mem_left _ hr)
      ((vanish p n).mul_mem_left _ hi),
      (vanish p n).add_mem ((vanish p n).mul_mem_left _ hi) ((vanish p n).mul_mem_left _ hr)⟩

lemma c_parts : z ∈ cvanish p n ↔ z.re ∈ vanish p n ∧ z.im ∈ vanish p n := Iff.rfl

lemma lift_small (h : u ∈ vanish p n) : lift p u ∈ cvanish p n :=
  ⟨h,(vanish p n).zero_mem⟩

lemma c_star (h : z ∈ cvanish p n) : star z ∈ cvanish p n := by
  rw [c_parts,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,zero_mul,add_zero]
  exact ⟨(c_parts.mp h).1,(vanish p n).neg_mem (c_parts.mp h).2⟩

lemma c_zero (h : read p z = 0) : z ∈ cvanish p 0 :=
  ⟨zero_jet.mpr (congrArg Complex.re h),zero_jet.mpr (congrArg Complex.im h)⟩

lemma inverse (h : read p z ≠ 0) : ∃ v, v*z = 1 := by
  have hn : evaluate p (z.re^2+z.im^2) ≠ 0 := by
    rw [map_add,map_pow,map_pow]
    intro he
    apply h
    apply Complex.ext
    · rw [read_re,Complex.zero_re]
      nlinarith [sq_nonneg (evaluate p z.im)]
    rw [read_im,Complex.zero_im]
    nlinarith [sq_nonneg (evaluate p z.re)]
  obtain ⟨g,hg⟩ := Conic.inverse_of_value hn
  refine ⟨lift p g * star z,?_⟩
  have eq : star z * z = lift p (z.re^2+z.im^2) := by
    apply QuadraticAlgebra.ext <;> simp only [lift_re,lift_im,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star] <;> ring
  rw [mul_assoc,eq,←map_mul,hg,map_one]

lemma c_divide (h : read p z ≠ 0) (hs : z*w ∈ cvanish p n) : w ∈ cvanish p n := by
  obtain ⟨v,hv⟩ := inverse h
  simpa only [←mul_assoc,hv,one_mul] using (cvanish p n).mul_mem_left v hs

end Heat.Helmholtz.ScalarJet
