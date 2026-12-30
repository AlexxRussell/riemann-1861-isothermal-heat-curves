module

public import Heat.Helmholtz.BiWaveSpeed

@[expose] public section

/-! Differentiate the speed profile four times. Only its final gradient can carry a new variation. -/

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

structure Profile (f : Batch p) (W : Fin 4 → Batch p) : Prop where
  speed : gram f f = W 0
  one : ∀ i, d i (W 0) = W 1 * d i f
  two : ∀ i, d i (W 1) = W 2 * d i f
  three : ∀ i, d i (W 2) = W 3 * d i f

variable {W : Fin 4 → Batch p} {U : Point}

lemma Profile.force (h : Profile f W) (hf : Jet s 4 f)
    (hw : ∀ j, Known (readAt p) s (W j))
    (hu : ∀ i, Lead (readAt p) s u x v (d i (W 3)) (U i)) (i j k l : Axis) :
    Lead (readAt p) s u x v (d i (d j (d k (d l (gram f f)))))
      (U i * normal f x j * normal f x k * normal f x l) := by
  have h₂ : Jet s 1 (W 2) :=
    Jet.up (hw 2) fun a => by rw [h.three];exact (hw _).mul (hf.lower a).base
  have h₁ : Jet s 2 (W 1) :=
    Jet.up (hw 1) fun a => by rw [h.two];exact h₂.mul (hf.lower a).down.down
  have ha : Lead (readAt p) s u x v (d i (d j (W 2))) (U i * normal f x j) := by
    rw [h.three]
    simpa only [mul_zero,add_zero] using!
      peak (w:=![i]) (n:=0) (f:=W 3) (g:=d j f) (hw 3) (hf.lower j).base
        (hu i) (((hf.lower j).lower i).base.lead)
  have hb : Lead (readAt p) s u x v (d i (d j (d k (W 1))))
      (U i * normal f x j * normal f x k) := by
    rw [h.two]
    simpa only [mul_zero,add_zero] using!
      peak (w:=![j,i]) h₂ (hf.lower k).down.down ha
        ((((hf.lower k).lower j).lower i).base.lead)
  rw [h.speed,h.one]
  simpa only [mul_zero,add_zero] using!
    peak (w:=![k,j,i]) h₁ (hf.lower l).down hb
      (((((hf.lower l).lower k).lower j).lower i).base.lead)

end BiWave

end Heat.Helmholtz.Rational
