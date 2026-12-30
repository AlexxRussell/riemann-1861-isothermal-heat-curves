module

public import Heat.Helmholtz.ReducedTransfer

@[expose] public section

/-! A dropped profile derivative is equivalent to the corresponding geometric degeneracy of the spatial germ. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}

variable {A B C : Scalar} {X Y Z : Umbilic.Vec o} {u v : germs o}

lemma cross_left (hr : IsUnit ((X ⨯₃ Y) ⬝ᵥ (X ⨯₃ Y))) (h : Z = u • X + v • Y) :
    X ⨯₃ Z = 0 ↔ v = 0 := by
  rw [h,map_add,map_smul,cross_self,smul_zero,zero_add,map_smul]
  constructor
  · intro he
    apply hr.mul_left_cancel
    rw [mul_comm,←smul_eq_mul,←smul_dotProduct,he,zero_dotProduct,mul_zero]
  intro he
  rw [he,zero_smul]

lemma cross_right (hr : IsUnit ((X ⨯₃ Y) ⬝ᵥ (X ⨯₃ Y))) (h : Z = u • X + v • Y) :
    Y ⨯₃ Z = 0 ↔ u = 0 := by
  apply cross_left (Y:=X) (u:=v)
  · rw [←cross_anticomm X Y,neg_dotProduct,dotProduct_neg,neg_neg]
    exact hr
  rw [h,add_comm]

lemma fixed_iff (hr : IsUnit ((X ⨯₃ Y) ⬝ᵥ (X ⨯₃ Y))) (h : Z = u • X + v • Y) :
    Z = 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro he
    exact ⟨(cross_right hr h).mp (by rw [he,map_zero]),(cross_left hr h).mp (by rw [he,map_zero])⟩
  rintro ⟨rfl,rfl⟩
  rw [h,zero_smul,zero_smul,zero_add]

lemma tangent_iff (ha : AnalyticAt ℝ A o) (hc : AnalyticAt ℝ C o) :
    Line.grad (Null.atPoint ha) ⨯₃ Line.grad (Null.atPoint hc) = 0 ↔ ∀ᶠ x in 𝓝 o, tangent A C x = 0 := by
  rw [Line.grad_at,Line.grad_at,Line.cross_pack]
  constructor
  · intro he
    have h (i) : ∀ᶠ x in 𝓝 o, tangent A C x i = 0 :=
      (Null.zero_iff _).mp (congrFun he i)
    exact (eventually_all.mpr h).mono fun _ hx => funext hx
  intro he
  funext i
  exact (Null.zero_iff _).mpr (he.mono fun _ hx => congrFun hx i)

lemma constant_iff (hc : AnalyticAt ℝ C o) :
    Line.grad (Null.atPoint hc) = 0 ↔ ∃ z, ∀ᶠ x in 𝓝 o, C x = z := by
  constructor
  · intro he
    rw [Line.grad_at] at he
    have h (i) : ∀ᶠ x in 𝓝 o, gradient C x i = 0 :=
      (Null.zero_iff _).mp (congrFun he i)
    refine ⟨C o,constant_germ ?_⟩
    filter_upwards [hc.eventually_analyticAt,eventually_all.mpr h] with x hx hz
    exact ⟨hx,fun u => by rw [D_grad u hx,show gradient C x = 0 from funext hz,zero_dotProduct]⟩
  rintro ⟨z,hz⟩
  have he : Null.atPoint hc = Null.const o z := (Null.eq_iff hc analyticAt_const).mpr hz
  rw [he,Umbilic.grad_const]

end Reduced

end Heat.Helmholtz.Rational
