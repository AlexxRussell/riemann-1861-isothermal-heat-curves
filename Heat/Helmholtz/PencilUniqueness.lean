module

public import Heat.Helmholtz.PencilSymbol

@[expose] public section

/-! Finite type for the two label equations. A scalar, two first
derivatives, and one Hessian component in a specified direction
suffice to determine a whole analytic solution germ. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Order

open Bivariate


variable {p : Labels} {f g : germs p} {s : System p}

lemma Jet.next_jet {n : ℕ} (hj : Jet (vanish p n) f) (hs : Solution s f)
    (hu : IsUnit s.res) : Jet (vanish p (n+1)) f := by
  obtain ⟨a,b,c,d⟩ := hs.prolong hu hj
  exact ⟨succ_jet.mpr ⟨hj.value,hj.x,hj.y⟩,
    succ_jet.mpr ⟨hj.x,hj.xx,by rw [yx]; exact hj.xy⟩,succ_jet.mpr ⟨hj.y,hj.xy,hj.yy⟩,
    succ_jet.mpr ⟨hj.xx,a,by rw [yx,yx]; exact b⟩,
    succ_jet.mpr ⟨hj.xy,b,by rw [yx]; exact c⟩,
    succ_jet.mpr ⟨hj.yy,c,d⟩⟩

theorem Solution.zero (hs : Solution s f) (hu : IsUnit s.res)
    (hj : Jet (vanish p 0) f) : f = 0 := by
  have h (n : ℕ) : Jet (vanish p n) f := by
    induction n with
    | zero => exact hj
    | succ n ih => exact ih.next_jet hs hu
  exact separated f (fun n => (h n).value)

def datum (s : System p) (f : germs p) : Fin 4 → ℝ :=
  ![evaluate p f,evaluate p (X f),evaluate p (Y f),
    evaluate p (2*s.d*X (X f)-s.c*X (Y f))]

lemma datum_sub (s : System p) (f g : germs p) : datum s (f-g) = datum s f - datum s g := by
  funext i
  fin_cases i <;> simp [datum,X,Y,mul_sub]
  ring

lemma Solution.zero_datum (hs : Solution s f) (hu : evaluate p s.res ≠ 0) (h : datum s f = 0) :
    f = 0 := by
  have h₀ : evaluate p f = 0 := congrFun h 0
  have hx : evaluate p (X f) = 0 := congrFun h 1
  have hy : evaluate p (Y f) = 0 := congrFun h 2
  have hh : evaluate p (2*s.d*X (X f)-s.c*X (Y f)) = 0 := congrFun h 3
  have h₁ := congrArg (evaluate p) hs.left
  have h₂ := congrArg (evaluate p) hs.right
  simp only [System.res,map_add,map_sub,map_mul,map_zero,map_ofNat,map_pow,
    h₀,hx,hy,mul_zero,add_zero] at h₁ h₂ hh hu
  have hd : (evaluate p s.c)^2 + 4*(evaluate p s.d)^2 ≠ 0 := by
    intro hz
    have a : evaluate p s.c = 0 := by nlinarith [sq_nonneg (evaluate p s.d)]
    have b : evaluate p s.d = 0 := by nlinarith
    simp [a,b] at hu
  have hxx : evaluate p (X (X f)) = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination evaluate p s.c * h₁ + 2 * evaluate p s.d * hh
  have hxy : evaluate p (X (Y f)) = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination 2 * evaluate p s.d * h₁ - evaluate p s.c * hh
  have hyy : evaluate p (Y (Y f)) = 0 := by simpa [hxx,hxy] using h₂
  exact hs.zero (unit_of_ne (by simpa only [System.res,map_add,map_sub,map_mul,map_ofNat,map_pow]
    using hu)) ⟨h₀,hx,hy,hxx,hxy,hyy⟩

theorem Solution.unique (hf : Solution s f) (hg : Solution s g) (hu : evaluate p s.res ≠ 0)
    (h : datum s f = datum s g) : f = g :=
  sub_eq_zero.mp ((hf.sub hg).zero_datum hu (by rw [datum_sub,h,sub_self]))

end Order

end Heat.Helmholtz.Fiber
