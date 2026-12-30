module

public import Heat.Helmholtz.BiWaveProfile

@[expose] public section

/-! At the highest unknown order, multiplication has the ordinary first-order product rule. -/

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

lemma peak {w : Path (n+1)} (hf : Jet s n f) (hg : Jet s n g)
    (h : Lead (readAt p) s u x v (atWord (n+1) f w) F)
    (k : Lead (readAt p) s u x v (atWord (n+1) g w) G) :
    Lead (readAt p) s u x v (atWord (n+1) (f*g) w)
      (F * readAt p x g + readAt p x f * G) := by
  induction n generalizing f g F G with
  | zero =>
    change Lead _ _ _ _ _ (d (w 0) (f*g)) _
    rw [d_mul]
    exact (h.right hg.base).add (k.left hf.base)
  | succ n ih =>
    have hh := ih (hf.lower (w 0)) hg.down (w:=Fin.tail w) h
      (jet_word hg (Fin.tail w)).lead
    have hk := ih hf.down (hg.lower (w 0)) (w:=Fin.tail w)
      (jet_word hf (Fin.tail w)).lead k
    change Lead _ _ _ _ _ (atWord (n+1) (d (w 0) (f*g)) (Fin.tail w)) _
    rw [d_mul,Ray.atWord_add]
    simpa only [mul_zero,add_zero,zero_mul,zero_add] using hh.add hk

lemma fourth (hf : Jet s 3 f) (hg : Jet s 3 g)
    (h : Lead (readAt p) s u x v (d i (d j (d k (d l f)))) F)
    (h' : Lead (readAt p) s u x v (d i (d j (d k (d l g)))) G) :
    Lead (readAt p) s u x v (d i (d j (d k (d l (f*g)))))
      (F * readAt p x g + readAt p x f * G) :=
  peak (w:=![l,k,j,i]) hf hg h h'

end BiWave

end Heat.Helmholtz.Rational
