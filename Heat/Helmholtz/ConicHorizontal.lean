module

public import Heat.Helmholtz.ConicProjection

@[expose] public section

/-! A nonstationary Gram matrix rules out a zero derivative at a horizontal null direction. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {T : Point → Point} {p u v : Point} {a b f : Scalar}

lemma grad_transport (ht : AnalyticAt ℝ T p) (hf : AnalyticAt ℝ f p)
    (he : ∀ y, T y ⬝ᵥ gradient f y = 0) (x : Point) :
    D (T p) (gradient f) p ⬝ᵥ x = -(D x T p ⬝ᵥ gradient f p) := by
  have hh := D_dot x ht (anaGrad hf)
  have hz : (fun y => T y ⬝ᵥ gradient f y) = fun _ => (0:ℝ) := funext he
  rw [hz,D_const,dotProduct_comm (T p),← D_grad_symm (T p) x hf] at hh
  exact eq_neg_of_add_eq_zero_right hh.symm

lemma gram_transport (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (k : ℝ)
    (he : ∀ x y : Point, x ⬝ᵥ Helmholtz.tangent a b p = 0 →
      y ⬝ᵥ Helmholtz.tangent a b p = 0 →
      D x (Helmholtz.tangent a b) p ⬝ᵥ y + D y (Helmholtz.tangent a b) p ⬝ᵥ x =
        k * (x ⬝ᵥ y)) : first a b p = -k • gram a b p := by
  have ht := anaTangent ha hb
  have hu (y : Point) : gradient a y ⬝ᵥ Helmholtz.tangent a b y = 0 := dot_self_cross _ _
  have hv (y : Point) : gradient b y ⬝ᵥ Helmholtz.tangent a b y = 0 := dot_cross_self _ _
  have ha' := grad_transport ht ha (fun y => (dotProduct_comm _ _).trans (hu y))
  have hb' := grad_transport ht hb (fun y => (dotProduct_comm _ _).trans (hv y))
  rw [Symbol.first_row ha hb,gram]
  funext i
  fin_cases i <;> simp <;> simp only [
    dotProduct_comm (gradient a p) (D _ _ _),dotProduct_comm (gradient b p) (D _ _ _),ha',hb']
  · linear_combination -he _ _ (hu p) (hu p)
  · linear_combination -he _ _ (hu p) (hv p)
  linear_combination -he _ _ (hv p) (hv p)

theorem horizontal_ne (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hd : Symbol.deviation a b p ≠ 0) (hn : Symbol.IsNull u v)
    (ht : leg u v (Helmholtz.tangent a b p) = 0) :
    alongC (ray u v) 1 (pack (anaTangent ha hb)) ≠ 0 := by
  intro hz
  obtain ⟨hu,hv⟩ := along_horizontal _ hz
  have hreg : Helmholtz.tangent a b p ≠ 0 := Symbol.deviation_ne_regular hd
  obtain ⟨k,hk⟩ := conformal hn hreg ht (fderiv ℝ (Helmholtz.tangent a b) p) hu hv
  apply hd
  rw [Symbol.deviation,gram_transport ha hb k hk,map_smul,cross_self,smul_zero]

end Heat.Helmholtz.Conic
