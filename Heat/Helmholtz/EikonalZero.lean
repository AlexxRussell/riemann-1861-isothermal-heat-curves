module

public import Heat.Helmholtz.EikonalRiccati

@[expose] public section

/-! A zero of the Riccati divergence propagates to all orders. A nonzero divergence supplies the potential algebraically. -/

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

open Line (vanish)
open Recovery (jet zero_of_mem mem_of_zero)

lemma cut_zero {I : Ideal (germs p)} {d : ℕ} :
    cut I d g = 0 ↔ g.re ∈ Recovery.jet I d ∧ g.im ∈ Recovery.jet I d := by
  rw [← map_zero (cut I d),cut_iff]
  simp only [QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero,map_zero]
  exact and_congr ⟨mem_of_zero,zero_of_mem⟩ ⟨mem_of_zero,zero_of_mem⟩

lemma riccati_zero (he : (2 : Q p) • G g = (-g^2) • N) (hg : ev p g = 0) : g = 0 := by
  have hz (d : ℕ) : g.re ∈ Recovery.jet (vanish p 0) d ∧ g.im ∈ Recovery.jet (vanish p 0) d := by
    induction d with
    | zero => exact ⟨congrArg Complex.re hg,congrArg Complex.im hg⟩
    | succ d ih =>
      have hh (i : Fin 3) : cut (vanish p 0) d (G g i) = 0 := by
        have hk := congrArg (cut (vanish p 0) d) (congrFun he i)
        simp only [Pi.smul_apply,smul_eq_mul,map_mul,map_neg (cut (vanish p 0) d),
          map_pow,cut_zero.mpr ih,zero_pow (by decide : (2:ℕ) ≠ 0),
          neg_zero,zero_mul] at hk
        apply ((two p).map (cut (vanish p 0) d)).mul_left_cancel
        rw [hk,mul_zero]
      exact ⟨Recovery.raise ih.1 (fun i => (cut_zero.mp (hh i)).1),
        Recovery.raise ih.2 (fun i => (cut_zero.mp (hh i)).2)⟩
  apply eq
  · exact Line.separated _ (fun d => Recovery.jet_point p d ▸ (hz d).1)
  exact Line.separated _ (fun d => Recovery.jet_point p d ▸ (hz d).2)

lemma inverse_potential (he : (2 : Q p) • G g = (-g^2) • N) (hg : IsUnit g) :
    ∃ s : Q p, IsUnit s ∧ G s = N ∧ s*g = 2 := by
  obtain ⟨t,ht⟩ := hg.exists_left_inv
  let s := 2*t
  have hs : s*g = 2 := by rw [show s = 2*t from rfl,mul_assoc,ht,mul_one]
  have hu : IsUnit (s*g) := hs.symm ▸ two p
  refine ⟨s,isUnit_of_mul_isUnit_left hu,?_,hs⟩
  funext i
  have hh := congrArg (fun f => G f i) hs
  have hk := congrFun he i
  simp only [G_mul,G_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh hk
  apply hg.mul_left_cancel
  apply (two p).mul_left_cancel
  linear_combination 2*hh - s*hk + g*N i*hs

end Heat.Helmholtz.Elliptic
