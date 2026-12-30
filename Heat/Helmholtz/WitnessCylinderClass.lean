module

public import Heat.Helmholtz.WitnessCylinderGram
public import Heat.Helmholtz.HessianClass

@[expose] public section

/-! Exact regularity and horizontal singularity of the exponential cylinder family. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Cylinder

lemma regular_iff (p : Point) :
    regular A B p ↔ Y p ≠ Z p ∨ (L p ≠ 0 ∧ X p ≠ Y p) := by
  have hy : Y p ≠ 0 := Real.exp_ne_zero _
  have hz : Z p ≠ 0 := Real.exp_ne_zero _
  rw [regular,dA.grad,dB.grad,cross_apply]
  constructor
  · intro hr
    by_cases h : Y p = Z p
    · right
      constructor
      · intro hl
        apply hr
        funext i
        fin_cases i <;> simp [hl,h]
      intro hx
      apply hr
      funext i
      fin_cases i <;> simp [hx,h] <;> ring
    exact .inl h
  rintro (hn|⟨hl,hx⟩) h
  · have he := congrFun h 0
    simp only [Matrix.cons_val,Pi.zero_apply] at he
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hy) hz)
      (sub_ne_zero.mpr hn.symm)
    linear_combination he
  have he := congrFun h 2
  simp only [Matrix.cons_val,Pi.zero_apply] at he
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hy) hl)
    (sub_ne_zero.mpr hx.symm)
  linear_combination he

theorem family : Family A B C 1 4 2 := by
  refine ⟨⟨_,_,graph,⟨?_,0,?_⟩,⟨fun _ => analyticAt_const,0,by norm_num⟩⟩,mark,curved⟩
  · intro p
    exact analyticAt_const.mul (Reg.eigen_analytic isOpen_univ (first_mode.onSet _) p (mem_univ _))
  norm_num [A,X,Y,Z]

lemma fixed_entry (p : Point) : Flows.gram A B p 0 = B p - 2 := by
  rw [Flows.gram,dA.grad,B]
  simp only [Matrix.cons_val,dot₃]
  linear_combination speed p

lemma first_vanish (p : Point) : first A B p 0 = 0 ∧ second A B p 0 = 0 := by
  have ha := Reg.eigen_analytic isOpen_univ (first_mode.onSet univ)
  have hb := Reg.eigen_analytic isOpen_univ (second_mode.onSet univ)
  have hs := Slice.all (fun q => ha q (mem_univ _)) (fun q => hb q (mem_univ _))
  have h : Along (tangent A B) (fun q => B q - 2) (fun _ => 0) := by
    have hi : Along (tangent A B) B (fun _ => 0) :=
      ⟨fun _ => hb _ (mem_univ _),fun q => by
        rw [D_grad _ (hb q (mem_univ _)),tangent,dot_cross_self]⟩
    exact (hi.sub (Along.const _ 2)).change fun _ => sub_zero _
  have h₀ (x) (_ : x ∈ (univ : Set Point)) := fixed_entry x
  exact ⟨by simpa using hs.first h₀ h p (mem_univ p),
    by simpa using hs.second (mem_univ p) h₀ h (Along.const _ 0)⟩

theorem fixed (U : Set Point) : Branch.SingularFixed U A B := by
  have he (x) : wedge A B x = wedge A B x 0 • ![1,0,0] := by
    obtain ⟨h,h'⟩ := first_vanish x
    funext i
    fin_cases i <;> simp [wedge,cross_apply,h,h']
  exact ⟨⟨![1,0,0],fun x _ => ⟨_,he x⟩⟩,fun x _ => by rw [he];simp [Bivariate.discriminant]⟩

end Cylinder

end Heat.Helmholtz.Witness
