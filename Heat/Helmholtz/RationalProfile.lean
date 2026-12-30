module

public import Heat.Helmholtz.RationalClosure

@[expose] public section

/-! A single eigenmode over the labelled pair. Splitting its Laplacian along the normal recovers both differential equations of the profile. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

variable {F G : ℕ → ℕ → Batch p}

variable {σ : Ω → ℝ}

structure Mode (X : Collection p) (F : ℕ → ℕ → Batch p) (σ : Ω → ℝ) : Prop where
  chart : Chart X.a X.b F
  eigen : lap (F 0 0) = const p σ*F 0 0

lemma fixed_const (p : Ω → Point) (X : Collection p) (σ : Ω → ℝ) :
    Fixed X (const p σ) := walk_const _ _

lemma fixed_lap (X : Collection p) : Fixed X (lap X.a) ∧ Fixed X (lap X.b) := by
  have ha : Fixed X X.a := by rw [Fixed,walk,normal,dotProduct_comm,dot_self_cross]
  have hb : Fixed X X.b := by rw [Fixed,walk,normal,dotProduct_comm,dot_cross_self]
  rw [X.left,X.right]
  exact ⟨((fixed_const _ _ _).mul ha).add ((fixed_const _ _ _).mul hb),
    ((fixed_const _ _ _).mul ha).add ((fixed_const _ _ _).mul hb)⟩

lemma Collection.rate_cancel (X : Collection p) (f : Batch p)
    (he : walk (normal X) (gram X.b X.b)*f = 0) : f = 0 := by
  funext x
  have h := congrFun he x
  rw [Pi.mul_apply,Pi.zero_apply] at h
  exact (Recovery.unit (X.rate x)).mul_left_cancel (h.trans (mul_zero _).symm)

lemma Mode.pencil (m : Mode X F σ) :
    contract (X.C 0 0) (X.D 0 0) 0 F 0 0 = const p σ *F 0 0 - drift X F ∧
    contract (X.U 0 0) (X.V 0 0) 1 F 0 0 = 0 := by
  let P := contract (X.C 0 0) (X.D 0 0) 0 F 0 0
  let Q := contract (X.U 0 0) (X.V 0 0) 1 F 0 0
  have he : P + drift X F + gram X.b X.b*Q = const p σ * F 0 0 := by
    rw [←m.eigen,m.chart.lap,X.square,X.mixed]
    simp only [P,Q,contract_at,drift]
    ring
  have hf := m.chart.fixed
  have hP : Fixed X P := m.chart.contracts (X.chartC.fixed _ _) (X.chartD.fixed _ _)
    fixed_zero 0 0
  have hQ : Fixed X Q := m.chart.contracts (X.chartU.fixed _ _) (X.chartV.fixed _ _)
    fixed_one 0 0
  have hd : Fixed X (drift X F) :=
    ((hf 1 0).mul (fixed_lap X).1).add ((hf 0 1).mul (fixed_lap X).2)
  have h : Q = 0 := by
    apply X.rate_cancel
    have hh := congrArg (walk (normal X)) he
    rw [walk_add,hP.add hd,walk_mul,hQ,(fixed_const _ _ _).mul (hf 0 0),mul_zero,add_zero,
      zero_add] at hh
    exact hh
  rw [h,mul_zero,add_zero] at he
  exact ⟨eq_sub_of_add_eq he,h⟩

end Heat.Helmholtz.Rational
