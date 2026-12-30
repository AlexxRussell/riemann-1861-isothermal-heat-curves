module

public import Heat.Helmholtz.RationalTracks

@[expose] public section

/-! The order-three spatial identity determines four leading label contractions. -/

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

lemma Tracked.step (hf : Tracked s n X F) (ha : Jet s (n+1) X.a) (hb : Jet s (n+1) X.b)
    (i j m : ℕ) (hm : i+j+m ≤ n) (he : Jet s (m+1) (F i j)) :
    Jet s m (F (i+1) j) ∧ Jet s m (F i (j+1)) := by
  apply pull_row (ha.le (by omega)) (hb.le (by omega))
  intro l
  simpa only [sub_sub_cancel] using (he.lower l).sub (hf.chain i j m hm l)

lemma Tracked.extract (hf : Tracked s n X F) (ha : Jet s (n+1) X.a) (hb : Jet s (n+1) X.b)
    (he : Jet s (n+1) (F 0 0)) : Prefix s (n+1) F := by
  have step (i j m : ℕ) (hm : i+j+m ≤ n+1) : Jet s m (F i j) := by
    induction i generalizing j m with
    | zero =>
      induction j generalizing m with
      | zero => exact he.le (by omega)
      | succ j ih => exact (hf.step ha hb 0 j m (by omega) (ih (m+1) (by omega))).2
    | succ i ih => exact (hf.step ha hb i j m (by omega) (ih j (m+1) (by omega))).1
  exact fun i j hij => step i j 0 hij

def quad (X : Collection p) (F G : ℕ → ℕ → Batch p) := contract (gram X.a X.a)
    (gram X.a X.b) (gram X.b X.b) (F + gram X.b X.b • G)

lemma quad_eq (X : Collection p) (F G : ℕ → ℕ → Batch p) :
    quad X F G = contract (X.C 0 0) (X.D 0 0) 0 F +
      gram X.b X.b • (contract (X.U 0 0) (X.V 0 0) 1 F +
        contract (X.C 0 0) (X.D 0 0) 0 G) +
      (gram X.b X.b * gram X.b X.b) • contract (X.U 0 0) (X.V 0 0) 1 G := by
  funext i j
  simp only [quad,contract_at,X.square,X.mixed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Heat.Helmholtz.Rational
