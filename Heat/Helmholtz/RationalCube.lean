module

public import Heat.Helmholtz.RationalProduct

@[expose] public section

/-! The symbol of a spatial cubic has zero trace because the entire first-order drift is known. -/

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

structure Cubic (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (f : Batch p) (A : Cube) : Prop where
  base : Jet s 2 f
  lap : Jet s 2 (Rational.lap f)
  top : ∀ i j k, Lead (readAt p) s u x v (d i (d j (d k f))) (A i j k)

lemma Cubic.trace (hf : Cubic s u x v f A) (k : Fin 3) :
    Trace s u x v (d k f) (fun i j => A i j k) 0 := by
  refine ⟨hf.base.lower k,by rw [lap_d];exact (hf.lap.lower k).base,
    fun i j => hf.top i j k,fun i => ?_⟩
  rw [lap_d]
  exact ((hf.lap.lower k).lower i).base.lead

lemma Cubic.harmonic (hf : Cubic s u x v f A) (hv : Probe (readAt p) s u x v) : Harmonic A := by
  refine ⟨fun i j k => ?_,fun i j k => ?_,fun i => ?_⟩
  · have he := hf.top i j k
    rw [d_comm i j] at he
    exact hv.unique he (hf.top j i k)
  · have he := hf.top i j k
    rw [d_comm j k] at he
    exact hv.unique he (hf.top i k j)
  have he := (hf.lap.lower i).base
  rw [lap_sum,d_sum] at he
  exact hv.kill he (Lead.sum fun j => hf.top i j j)

end Heat.Helmholtz.Rational
