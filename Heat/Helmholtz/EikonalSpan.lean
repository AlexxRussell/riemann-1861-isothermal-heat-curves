module

public import Heat.Helmholtz.EikonalDivergence

@[expose] public section

/-! The differential of every basic complex scalar lies in the span of the label differentials, with basic coefficients. -/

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

lemma two_span (hu : IsUnit ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B))) (hc : (A ⨯₃ B) ⬝ᵥ C = 0) :
    ∃ a b : Q p, C = a • A + b • B := by
  let r := (B ⬝ᵥ B)*(A ⬝ᵥ C)-(A ⬝ᵥ B)*(B ⬝ᵥ C)
  let s := (A ⬝ᵥ A)*(B ⬝ᵥ C)-(A ⬝ᵥ B)*(A ⬝ᵥ C)
  obtain ⟨u,he⟩ := hu.exists_left_inv
  refine ⟨u*r,u*s,vector_ext fun W => ?_⟩
  have hh := Recovery.metric_formula A B C W
  dsimp only at hh
  rw [hc,zero_mul] at hh
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm W C,dotProduct_comm W A,dotProduct_comm W B]
  unfold r s
  linear_combination u*hh - (C ⬝ᵥ W)*he

lemma two_zero (hu : IsUnit ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B))) (hh : f • A + g • B = 0) :
    f = 0 ∧ g = 0 := by
  have ht := congrArg (fun X => (X ⨯₃ B) ⬝ᵥ (A ⨯₃ B)) hh
  have hk := congrArg (fun X => (A ⨯₃ X) ⬝ᵥ (A ⨯₃ B)) hh
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,
    smul_zero,add_zero,zero_add,smul_dotProduct,smul_eq_mul,map_zero,LinearMap.zero_apply,
    zero_dotProduct] at ht hk
  exact ⟨hu.mul_right_cancel (by rw [ht,zero_mul]),hu.mul_right_cancel (by rw [hk,zero_mul])⟩

lemma cross_unit (hs : System M X) : IsUnit ((ga X ⨯₃ gb X) ⬝ᵥ (ga X ⨯₃ gb X)) := by
  rw [← vert_eq]
  exact vert_area hs

lemma basic_coeff (hs : System M X) (he : G g = u • ga X + v • gb X) : Basic X u ∧ Basic X v := by
  unfold Basic
  apply two_zero (cross_unit hs)
  apply dotProduct_eq_zero_iff.mp
  intro W
  have hh := hess_symm g (vert X) W
  have ha : move (vert X) (ga X) ⬝ᵥ W = move W (ga X) ⬝ᵥ vert X :=
    hess_symm (emb p X.a) _ _
  have hb : move (vert X) (gb X) ⬝ᵥ W = move W (gb X) ⬝ᵥ vert X :=
    hess_symm (emb p X.b) _ _
  unfold hess at hh
  simp only [he,move_add,move_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,ha,hb,
    dotProduct_comm (ga X) (vert X),dotProduct_comm (gb X) (vert X),vert_ga,vert_gb] at hh
  rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
  linear_combination hh

theorem Basic.decompose (hh : Basic X g) (hs : System M X) :
    ∃ u v : Q p, Basic X u ∧ Basic X v ∧ G g = u • ga X + v • gb X := by
  unfold Basic along at hh
  rw [vert_eq] at hh
  obtain ⟨u,v,he⟩ := two_span (cross_unit hs) hh
  obtain ⟨hu,hv⟩ := basic_coeff hs he
  exact ⟨u,v,hu,hv,he⟩

end Heat.Helmholtz.Elliptic
