module

public import Heat.Helmholtz.BiWaveProduct

@[expose] public section

/-! The fourth derivative of squared speed measures the fifth tensor contracted with the gradient. -/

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

def normal (f : Batch p) (x : Ω) := fun i => readAt p x (d i f)

def Measured (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (f : Batch p) (T : Fifth) :=
  ∀ i j k l m, Lead (readAt p) s u x v (d i (d j (d k (d l (d m f))))) (T i j k l m)

variable {T : Fifth}

lemma speed (hf : Jet s 4 f) (ht : Measured s u x v f T) (i j k l : Axis) :
    Lead (readAt p) s u x v (d i (d j (d k (d l (gram f f)))))
      (2 * (normal f x ⬝ᵥ T i j k l)) := by
  simp only [gram,vector,dotProduct,d_sum,normal,Finset.mul_sum]
  apply Lead.sum
  intro m
  convert fourth (hf.lower m) (hf.lower m) (ht i j k l m) (ht i j k l m) using 1
  ring

end BiWave

end Heat.Helmholtz.Rational
