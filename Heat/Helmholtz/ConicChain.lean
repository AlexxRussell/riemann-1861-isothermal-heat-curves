module

public import Heat.Helmholtz.ConicGraph

@[expose] public section

/-! Three minors on the rank-one graph where the Hessian direction varies. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {x y r t s : SeqC}

lemma det012 (h : Tail x y r) (g : Tail x r s) (t : SeqC) :
    let u := graphRow x y t
    volumeC (u 0) (u 1) (u 2) = s 0 * (x 1)^3 * (t 0)^3 := by
  have h1 := h 0
  have h2 := h 1
  have g1 := g 0
  norm_num [leib,nextC] at h1 h2 g1
  simp [volumeC_formula,graphRow,leib,nextC,h1,h2,g1]
  ring

lemma det123 (h : Tail x y r) (g : Tail x r s) (ht : t 0 = 0) :
    let u := graphRow x y t
    volumeC (u 1) (u 2) (u 3) = 6 * s 0 * (x 1)^3 * (t 1)^3 := by
  have h1 := h 0
  have h2 := h 1
  have g1 := g 0
  norm_num [leib,nextC] at h1 h2 g1
  simp [volumeC_formula,graphRow,leib,nextC,h1,h2,g1,ht]
  ring

lemma det024 (h : Tail x y r) (g : Tail x r s) (hx : x 1 = 0) (t : SeqC) :
    let u := graphRow x y t
    volumeC (u 0) (u 2) (u 4) = 3 * s 0 * (x 2)^3 * (t 0)^3 := by
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  have h4 := h 3
  have g1 := g 0
  have g2 := g 1
  norm_num [leib,nextC] at h1 h2 h3 h4 g1 g2
  simp [volumeC_formula,graphRow,leib,nextC,h1,h2,h3,h4,g1,g2,hx]
  ring

end Heat.Helmholtz.Conic
