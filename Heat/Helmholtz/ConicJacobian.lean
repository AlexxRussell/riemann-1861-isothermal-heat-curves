module

public import Heat.Helmholtz.ConicIdeal

@[expose] public section

/-! The seven rows can be formed directly from the three modes, without choosing a graph. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {p : Point} {n : ℕ} {G H : Fin 3 → germs p}

def cof (G : Fin 3 → germs p) : Fin 3 → Fin 3 → germs p :=
  ![Line.grad (G 1) ⨯₃ Line.grad (G 2),Line.grad (G 2) ⨯₃ Line.grad (G 0),Line.grad (G 0) ⨯₃ Line.grad (G 1)]

def adj (G : Fin 3 → germs p) (i : Fin 3 × Fin 3) := cof G i.1 i.2

def jac (G : Fin 3 → germs p) := Line.grad (G 2) ⬝ᵥ (Line.grad (G 0) ⨯₃ Line.grad (G 1))

lemma adj_terms (G H : Fin 3 → germs p) :
    terms (adj G) (expand H) =
      Line.grad (H 0) ⬝ᵥ (Line.grad (G 1) ⨯₃ Line.grad (G 2)) +
      Line.grad (H 1) ⬝ᵥ (Line.grad (G 2) ⨯₃ Line.grad (G 0)) +
      Line.grad (H 2) ⬝ᵥ (Line.grad (G 0) ⨯₃ Line.grad (G 1)) := by
  rw [terms,Fintype.sum_prod_type,Fin.sum_univ_three]
  simp only [adj,cof,Matrix.cons_val,expand,Line.grad,dotProduct,mul_comm]

lemma difference (A B D U V W : Fin 3 → germs p) :
    (U-A) ⬝ᵥ (V ⨯₃ W) + (V-B) ⬝ᵥ (W ⨯₃ A) + (W-D) ⬝ᵥ (A ⨯₃ B) =
      W ⬝ᵥ (U ⨯₃ V) - D ⬝ᵥ (A ⨯₃ B) := by
  rw [sub_dotProduct,sub_dotProduct,sub_dotProduct,triple_product_permutation W U V,
    triple_product_permutation A V W,triple_product_permutation B W A]
  abel

lemma sharp (hg : jac G = 0) (hh : jac H = 0)
    (hv : ∀ i, (H-G) i ∈ vanish p (n+1)) :
    terms (adj G) (expand (H-G)) ∈ vanish p (n+n+1) := by
  have hs (i) := grad_small (a' := H i) (a := G i) (n := n) (hv i)
  have hz : small n (Line.grad (G 0)-Line.grad (G 0)) := by
    rw [sub_self]
    exact fun _ => (vanish p n).zero_mem
  have h₁ := (hs 0).dot ((hs 1).delta (hs 2))
  have h₂ := (hs 1).dot ((hs 2).delta hz)
  have he := difference (Line.grad (G 0)) (Line.grad (G 1)) (Line.grad (G 2)) (Line.grad (H 0)) (Line.grad (H 1)) (Line.grad (H 2))
  unfold jac at hg hh
  rw [hg,hh,sub_zero] at he
  rw [dotProduct_sub] at h₁ h₂
  have hx := (vanish p _).add_mem h₁ h₂
  have ht : terms (adj G) (expand (H-G)) = _ := adj_terms G (H-G)
  rw [ht]
  simp only [Pi.sub_apply,grad_sub]
  rw [← sub_zero ((_ + _ + _) : germs p),← he]
  convert hx using 1
  abel

end Heat.Helmholtz.Conic
