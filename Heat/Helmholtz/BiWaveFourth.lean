module

public import Heat.Helmholtz.BiWaveTrace

@[expose] public section

/-! A biharmonic fourth-order array supported on a line vanishes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

abbrev Fourth := Axis → Axis → Axis → Point

structure Fourth.Symmetric (Q : Fourth) : Prop where
  first : ∀ i j k l, Q i j k l = Q j i k l
  second : ∀ i j k l, Q i j k l = Q i k j l
  third : ∀ i j k l, Q i j k l = Q i j l k

def Fourth.Double (Q : Fourth) := (∑ i, ∑ j, Q i i j j) = 0
def Fourth.Kills (Q : Fourth) (N : Point) := ∀ i j k, N ⬝ᵥ Q i j k = 0

variable {Q : Fourth}

lemma Fourth.Symmetric.swap (h : Q.Symmetric) (i j k l : Axis) :
    Q i j k l = Q k l i j := by
  rw [h.second,h.first,h.third,h.second k i]

lemma Fourth.zero (hs : Q.Symmetric) (hd : Q.Double)
    (hn : Q.Kills N) (hy : Q.Kills Y) (h : N ⨯₃ Y ≠ 0) (i j k l : Axis) :
    Q i j k l = 0 := by
  let M : Axis → Point := fun x y => ∑ z, Q z z x y
  have hm (x y) : M x y = M y x :=
    Finset.sum_congr rfl fun z _ => hs.third _ _ _ _
  have hv (V : Point) (hk : Q.Kills V) (x : Axis) : V ⬝ᵥ M x = 0 := by
    simp only [dotProduct,M,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun z _ => hk z z x
  have ht : ∑ x, M x x = 0 := (Finset.sum_comm.trans hd)
  have he := matrix_zero h hm (hv _ hn) (hv _ hy) ht
  refine matrix_zero (M:=Q i j) h (hs.third i j) (hn i j) (hy i j) ?_ k l
  exact (Finset.sum_congr rfl fun z _ => hs.swap i j z z).trans (he i j)

end BiWave

end Heat.Helmholtz.Rational
