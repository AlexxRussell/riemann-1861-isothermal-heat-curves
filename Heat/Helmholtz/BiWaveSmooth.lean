module

public import Heat.Helmholtz.BiWaveChain

@[expose] public section

/-! Leading variations satisfy symmetry and the double-trace condition. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

open Ray (Path atWord jet_word)
variable {Ω I J : Type} [Fintype J] {p : Ω → Point}
  {s : I → Batch p} {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {f g : Batch p} {n : ℕ} {F G : ℝ}

variable {T : Fifth} {W : Fin 4 → Batch p} {U : Point}

lemma Measured.symmetric (h : Measured s u x v f T) (hv : Probe (readAt p) s u x v)
    (i : Axis) : (T i).Symmetric := by
  constructor <;> intro j k l m
  · exact hv.unique (h i j k l m) (by rw [d_comm j k];exact h i k j l m)
  · exact hv.unique (h i j k l m) (by rw [d_comm k l];exact h i j l k m)
  exact hv.unique (h i j k l m) (by rw [d_comm l m];exact h i j k m l)

lemma Measured.smooth (h : Measured s u x v f T) (hv : Probe (readAt p) s u x v)
    (hl : Jet s 1 (lap (lap f))) : Smooth T := by
  refine ⟨fun i j k l m => hv.unique (h i j k l m) ?_,h.symmetric hv,fun i => ?_⟩
  · rw [d_comm]
    exact h j i k l m
  apply hv.kill (hl.lower i).base
  rw [lap_sum,lap_sum]
  simp only [d_sum]
  exact Lead.sum (fun j => Lead.sum (fun k => h i j j k k))

lemma Measured.forced (h : Measured s u x v f T) (hv : Probe (readAt p) s u x v)
    (hp : Profile f W) (hf : Jet s 4 f)
    (hw : ∀ j, Known (readAt p) s (W j))
    (hu : ∀ i, Lead (readAt p) s u x v (d i (W 3)) (U i)) : Forced T (normal f x) U :=
  fun i j k l => hv.unique (speed hf h i j k l) (hp.force hf hw hu i j k l)

end BiWave

end Heat.Helmholtz.Rational
