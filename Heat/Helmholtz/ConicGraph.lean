module

public import Heat.Helmholtz.ConicLeibniz
public import Heat.Helmholtz.ConicIntrinsic

@[expose] public section

/-! Factor the Jacobian cofactors in a graph chart. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {p : Point} {G : Fin 3 → germs p} {m l ρ χ : germs p}

def tangent (G : Fin 3 → germs p) := Line.grad (G 0) ⨯₃ Line.grad (G 1)

def Graph (G : Fin 3 → germs p) (m l : germs p) :=
  Line.grad (G 2) = m • Line.grad (G 0) + l • Line.grad (G 1)

lemma Graph.factor (h : Graph G m l) :
    cof G = ![-(m • tangent G),-(l • tangent G),tangent G] := by
  unfold Graph at h
  rw [cof,h]
  simp only [tangent,cross_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  funext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

def graphRow (u v t : SeqC) (k : ℕ) : Direction :=
  ![-leib k u t,-leib k v t,t k]

lemma Graph.symbol (h : Graph G m l) (w : Direction) (k : ℕ) :
    symbolC w G k = graphRow (jets w m) (jets w l) (vectorJets w (tangent G)) k := by
  funext i
  fin_cases i <;> simp [symbolC,h.factor,alongC_neg,alongC_smul,graphRow,vectorJets]

lemma Graph.det (h : Graph G m l) (w : Direction) (i j k : ℕ) :
    let r := graphRow (jets w m) (jets w l) (vectorJets w (tangent G))
    detC w G i j k = volumeC (r i) (r j) (r k) := by
  simp only [detC,h.symbol]

def Tail (x y r : SeqC) := ∀ k, y (k+1) = leib k r (nextC x)

lemma tail_of_grad (w : Direction) (h : Line.grad l = ρ • Line.grad m) :
    Tail (jets w m) (jets w l) (jets w ρ) := by
  intro k
  have hs : vectorJets w (Line.grad m) = nextC (jets w m) := by
    funext n
    rw [nextC,jets,J_succ]
    rfl
  rw [jets,J_succ,h,alongC_smul,hs]

end Heat.Helmholtz.Conic
