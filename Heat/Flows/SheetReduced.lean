module

public import Heat.Flows.SheetFirst

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

variable {s : Rows p}

def reducedData (s : Rows p) (f : germs p) : Fin 2 → ℝ :=
  ![evaluate p f,evaluate p (s.v*X f-s.u*Y f)]

lemma Reduced.first (h : Reduced s f g) (hn : evaluate p (norm s) ≠ 0)
    (hf : reducedData s f = 0) (hg : evaluate p g = 0) : One (vanish p 0) f := by
  have h₁ := congrArg (evaluate p) h.left
  have h₂ : evaluate p (s.v*X f-s.u*Y f) = 0 := congrFun hf 1
  simp only [norm,map_add,map_mul,map_sub,map_pow,map_ofNat,hg,mul_zero] at h₁ h₂ hn
  have hd : (evaluate p s.u)^2 + (evaluate p s.v)^2 ≠ 0 := by
    intro hz
    have a : evaluate p s.u = 0 := by nlinarith [sq_nonneg (evaluate p s.v)]
    have b : evaluate p s.v = 0 := by nlinarith
    simp [a,b] at hn
  refine ⟨congrFun hf 0,?_,?_⟩
  · change evaluate p (X f) = 0
    apply mul_left_cancel₀ hd
    linear_combination evaluate p s.u * h₁ + evaluate p s.v * h₂
  change evaluate p (Y f) = 0
  apply mul_left_cancel₀ hd
  linear_combination evaluate p s.v * h₁ - evaluate p s.u * h₂

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Module.End ℝ V}

def reducedObservation (e : Model V p) (s : Rows p) (hr : evaluate p (norm s) ≠ 0)
    (h : ∀ v, Reduced s (e.expr v) (e.expr (A v))) : Fields.Observation A 2 where
  read :=
    { toFun := fun v => reducedData s (e.expr v)
      map_add' := by
        intro x y
        rw [e.add]
        funext i
        fin_cases i <;> simp [reducedData,X,Y,mul_add]
        ring
      map_smul' := by
        intro c x
        rw [e.scale]
        funext i
        fin_cases i <;> simp [reducedData,X,Y]
        ring }
  detects := by
    intro S ha hz
    have hj (n : ℕ) : ∀ v ∈ S, One (vanish p n) (e.expr v) := by
      induction n with
      | zero =>
        intro v hv
        exact (h v).first hr (hz v hv) (congrFun (hz _ (ha v hv)) 0)
      | succ n ih =>
        intro v hv
        exact (h v).next (ih v hv) (ih _ (ha v hv)) (unit_of_ne hr)
    exact fun v hv => e.separates v (separated _ fun n => (hj n v hv).value)

lemma first_res {a b u v : ℝ} (ha : b^2 < a) (hd : u ≠ 0 ∨ v ≠ 0) :
    u^2-2*b*u*v+a*v^2 ≠ 0 := by
  by_cases h : v = 0
  · simpa [h] using pow_ne_zero 2 (hd.resolve_right (not_not.mpr h))
  have hh := mul_pos (sq_pos_of_ne_zero h) (sub_pos.mpr ha)
  nlinarith [sq_nonneg (u-b*v)]

theorem Row.first_order {S T : Row p} (e : Model V p) (h : S.elliptic)
    (ha : S.a = T.a) (hb : S.b = T.b)
    (hd : evaluate p S.u ≠ evaluate p T.u ∨ evaluate p S.v ≠ evaluate p T.v)
    (hS : ∀ y, S.law (e.expr y) (e.expr (A y)))
    (hT : ∀ y, T.law (e.expr y) (e.expr (A y))) :
    Nonempty (Fields.Observation A 2) := by
  have hn : evaluate p (norm (S.combine T)) ≠ 0 := by
    simp only [Row.combine,norm,map_sub,map_add,map_mul,map_pow,map_ofNat]
    exact first_res h (hd.imp sub_ne_zero.mpr sub_ne_zero.mpr)
  refine ⟨reducedObservation e _ hn ?_⟩
  intro y
  have hh := Row.compare (hS y) (hT y)
  exact ⟨by simpa [Row.combine,ha,hb] using hh.left,hh.right⟩

end TwoSheet
end Heat.Flows
