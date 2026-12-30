module

public import Heat.Helmholtz.JetUnique

@[expose] public section

/-! Exact comparison of scalar solutions in the spatial analytic germ ring. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}

variable {C : Fin 3 → germs p} {D : germs p} {N M : ℕ}


open Cylinder (Spec)

def kinetic (r : germs p) := ∑ i, Line.grad r i ^ 2

def pressure (s : Spec) (F : ℕ → germs p) := const p s.δ - const p s.η * F 1

structure Field (s : Spec) (p : Point) where
  r : germs p
  b : germs p
  F : ℕ → germs p
  drift : Line.lap r = const p s.μ * r + const p s.η * b
  wave : Line.lap b = const p s.ν * b
  chain : ∀ j t, diff t (F j) = F (j+1)*diff t r
  energy : F 2 * kinetic r = const p s.σ * F 0 -
    const p s.μ * r * F 1 + pressure s F * b
  qinv : germs p
  invert : qinv * pressure s F = 1
  regular : evaluate p (kinetic r) ≠ 0
  curved : evaluate p (F 2) ≠ 0

variable {s : Spec} (A B : Field s p)

def compare (A B : Field s p) : System p where
  f := B.r-A.r
  g := B.b-A.b
  X j := B.F j - A.F j
  r := A.r
  H j := B.F (j+1)
  μ := s.μ
  η := s.η
  ν := s.ν
  drift := by rw [trace_sub,B.drift,A.drift]; ring
  wave := by rw [trace_sub,B.wave,A.wave]; ring
  chain := by intro j t; rw [diff_sub,B.chain,A.chain,diff_sub]; ring

def weight (A : Field s p) := A.qinv * A.F 2

def coupling (A B : Field s p) (i : Fin 3) :=
  weight A * (Line.grad B.r i + Line.grad A.r i)

def pivot (A B : Field s p) := A.qinv * kinetic B.r

lemma flux :
    terms (coupling A B) (Line.grad (compare A B).f) =
      weight A * (kinetic B.r - kinetic A.r) := by
  simp only [terms,kinetic,coupling,compare,Line.grad,diff_sub,Fin.sum_univ_three]
  ring

lemma compare_energy :
    let Y := compare A B
    Y.g - terms (coupling A B) (Line.grad Y.f) - pivot A B * Y.X 2 =
      A.qinv * (-const p s.σ * Y.X 0 + const p s.μ * B.F 1 * Y.f +
        (const p s.μ * A.r + const p s.η * B.b) * Y.X 1) := by
  dsimp only
  rw [flux]
  have hh := A.invert
  have ha := A.energy
  have hb := B.energy
  unfold pressure at hh ha hb
  simp only [weight,pivot,compare]
  linear_combination A.qinv * ha - A.qinv * hb - (B.b - A.b) * hh

lemma inverse_nonzero : evaluate p A.qinv ≠ 0 := by
  intro he
  have hx := congrArg (evaluate p) A.invert
  rw [map_mul,he,zero_mul,map_one] at hx
  exact zero_ne_one hx

lemma compare_model : Model (compare A B) (coupling A B) (pivot A B) := by
  refine ⟨?_,A.regular,?_⟩
  · rw [compare_energy]
    exact .mul _ (.add (.add (.mul _ (.profile (by decide))) (.mul _ .f))
      (.mul _ (.profile le_rfl)))
  rw [pivot,map_mul]
  exact mul_ne_zero (inverse_nonzero A) B.regular

end Heat.Helmholtz.ScalarJet
