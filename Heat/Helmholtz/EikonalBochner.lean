module

public import Heat.Helmholtz.EikonalTrace

@[expose] public section

/-! The flat Riccati equation for a unit field along its complex characteristic direction. -/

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

lemma UnitRay.trace (h : UnitRay N B L) (hs : Shape N L k u) : divg N = 2*k := by
  rw [divg_eq]
  unfold Shape at hs
  simp only [hs]
  exact trace_shape h.one h.null _ _

lemma UnitRay.square (h : UnitRay N B L) (hs : Shape N L k u) (A : V p) :
    move (move A N) N =
      k^2 • plane N A + (2*k*u*(A ⬝ᵥ L)) • L := by
  have hh : move A N ⬝ᵥ L = k*(A ⬝ᵥ L) := by
    rw [hs,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,plane_form,
      h.tangent,h.null,smul_zero,mul_zero,sub_zero,add_zero]
  have he : plane N (move A N) = move A N := by
    rw [plane,h.normal,zero_smul,sub_zero]
  rw [hs (move A N),he,hh,hs]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma UnitRay.flat (h : UnitRay N B L) (i : Fin 3) :
    -(along N (move (base p i) N i)) = move (move (base p i) N) N i := by
  have hh := Elliptic.flat (base p i) N N
  rw [h.parallel,move_base,sub_zero] at hh
  have hz : move (base p i) 0 = (0 : V p) := funext fun _ => along_zero _
  rw [hz,zero_sub] at hh
  exact congrFun hh i

theorem UnitRay.bochner (h : UnitRay N B L) :
    2*along N (divg N) + divg N^2 = 0 := by
  obtain ⟨k,t,hs⟩ := h.shape
  have he : -along N (divg N) = 2*k^2 := by
    rw [divg_eq,along_sum,← Finset.sum_neg_distrib]
    simp only [h.flat,h.square hs]
    exact trace_shape h.one h.null _ _
  rw [h.trace hs] at he ⊢
  linear_combination -2*he

end Heat.Helmholtz.Elliptic
