module

public import Heat.Helmholtz.BiWaveFourth

@[expose] public section

/-! Two independent null directions force a biharmonic fifth-order tensor to vanish. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

abbrev Fifth := Axis → Fourth

def Flat (T : Fifth) (V : Point) := ∀ i, (T i).Kills V

structure Smooth (T : Fifth) : Prop where
  first : ∀ i j k l m, T i j k l m = T j i k l m
  tail : ∀ i, (T i).Symmetric
  trace : ∀ i, (T i).Double

variable {T : Fifth}

lemma vanishes (h : N ⨯₃ Y ≠ 0) (hs : Smooth T)
    (hn : Flat T N) (hy : Flat T Y) (i j k l m : Axis) :
    T i j k l m = 0 :=
  Fourth.zero (hs.tail i) (hs.trace i) (hn i) (hy i) h j k l m

lemma Smooth.swap (hs : Smooth T) (i j k l m : Axis) :
    T i j k l m = T m j k l i := by
  rw [(hs.tail i).third,(hs.tail i).second,(hs.tail i).first,hs.first,
    (hs.tail m).first,(hs.tail m).second,(hs.tail m).third]

lemma Flat.front (hn : Flat T N) (hs : Smooth T) (j k l m : Axis) :
    N ⬝ᵥ (fun i => T i j k l m) = 0 := by
  convert hn m j k l using 2
  exact funext fun i => hs.swap i j k l m

lemma flat_of_slice (hs : Smooth T) (hn : Flat T N) (hi : N ⨯₃ axis i ≠ 0)
    (hh : ∀ j k l, T i i j k l = 0) (j k l m r : Axis) : T j k l m r = 0 := by
  have hi' : (T i).Kills (axis i) := by
    intro j k l
    rw [axis,single_one_dotProduct,(hs.tail i).third,(hs.tail i).second,(hs.tail i).first]
    exact hh _ _ _
  have ht := Fourth.zero (hs.tail i) (hs.trace i) (hn i) hi' hi
  refine vanishes hi hs hn (fun a b c d => ?_) j k l m r
  rw [axis,single_one_dotProduct,hs.swap]
  exact ht _ _ _ _

end BiWave

end Heat.Helmholtz.Rational
