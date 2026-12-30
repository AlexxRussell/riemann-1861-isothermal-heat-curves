module

public import Heat.Flows.ReducedProlong

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : Coeff p} {R : Residual p} {J : Ideal (germs p)}

/-- The sixth coordinate complements the top equation. Unlike solving
for one leading coefficient, this works at either nonzero coefficient. -/
def datum (R : Residual p) (f : germs p) : Fin 6 → ℝ :=
  ![evaluate p f,evaluate p (X f),evaluate p (Y f),
    evaluate p (X (X f)),evaluate p (X (Y f)),
    evaluate p (R.s*X (X (X f))-R.r*X (X (Y f)))]

lemma first (hd : D.transverse f = 0) (hR : R.act f = 0)
    (hu : evaluate p (D.resultant R.r R.s) ≠ 0)
    (h : datum R f = 0) : Third (vanish p 0) f := by
  have h₀ : evaluate p f = 0 := congrFun h 0
  have hx : evaluate p (X f) = 0 := congrFun h 1
  have hy : evaluate p (Y f) = 0 := congrFun h 2
  have hxx : evaluate p (X (X f)) = 0 := congrFun h 3
  have hxy : evaluate p (X (Y f)) = 0 := congrFun h 4
  have hh : evaluate p (R.s*X (X (X f))-R.r*X (X (Y f))) = 0 := congrFun h 5
  have h₁ := congrArg (evaluate p) hd
  have h₂ := congrArg (evaluate p) hR
  simp only [Residual.act,Coeff.transverse,Coeff.op,Coeff.resultant,map_add,map_sub,map_mul,
    map_zero,map_pow,hx,hy,hxx,hxy,mul_zero,add_zero,zero_add] at h₁ h₂ hh hu
  have hn : (evaluate p R.r)^2+(evaluate p R.s)^2 ≠ 0 := by
    intro hz
    have a : evaluate p R.r = 0 := by nlinarith [sq_nonneg (evaluate p R.s)]
    have b : evaluate p R.s = 0 := by nlinarith
    simp [a,b] at hu
  refine ⟨⟨h₀,hx,hy,hxx,hxy,h₁⟩,zero_jet.mpr ?_,zero_jet.mpr ?_⟩
  · apply mul_left_cancel₀ hn
    linear_combination evaluate p R.r*h₂ + evaluate p R.s*hh
  apply mul_left_cancel₀ hn
  linear_combination evaluate p R.s*h₂ - evaluate p R.r*hh

theorem zero_datum (hd : D.transverse f = 0) (hR : R.act f = 0)
    (hu : evaluate p (D.resultant R.r R.s) ≠ 0) (h : datum R f = 0) : f = 0 := by
  have all (n : ℕ) : Third (vanish p n) f := by
    induction n with
    | zero => exact first hd hR hu h
    | succ n ih => exact ih.next hd hR (unit_of_ne hu)
  exact separated _ fun n => (all n).value

end Reduced
end Heat.Flows
