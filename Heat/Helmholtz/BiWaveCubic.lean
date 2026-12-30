module

public import Heat.Helmholtz.BiWavePlane

@[expose] public section

/-! Four scalar readings determine the surviving fifth-order symbol. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

variable {T : Fifth}

lemma vanish3 {C : Axis → Axis → Point} (hs : Separates N i j)
    (h₁ : ∀ a b c, C a b c = C b a c)
    (h₂ : ∀ a b c, C a b c = C a c b)
    (hn : ∀ a b, N ⬝ᵥ C a b = 0)
    (hiii : C i i i = 0) (hiij : C i i j = 0)
    (hijj : C i j j = 0) (hjjj : C j j j = 0)
    (a b c : Axis) : C a b c = 0 := by
  have hii := hs _ (hn i i) hiii hiij
  have hij := hs _ (hn i j) ((h₂ _ _ _).trans hiij) hijj
  have hjj := hs _ (hn j j) ((h₂ _ _ _).trans ((h₁ _ _ _).trans hijj)) hjjj
  have hi (x) := hs _ (hn i x)
    ((h₂ _ _ _).trans (congrFun hii x)) ((h₂ _ _ _).trans (congrFun hij x))
  have hj (x) := hs _ (hn j x)
    ((h₂ _ _ _).trans ((h₁ _ _ _).trans (congrFun hij x)))
    ((h₂ _ _ _).trans (congrFun hjj x))
  exact congrFun (hs _ (hn a b)
    ((h₂ _ _ _).trans ((h₁ _ _ _).trans (congrFun (hi a) b)))
    ((h₂ _ _ _).trans ((h₁ _ _ _).trans (congrFun (hj a) b)))) c

lemma determine (hs : Smooth T) (hn : Flat T N) (hi : N ⨯₃ axis i ≠ 0)
    (hc : Separates N i j)
    (h₁ : T i i i i i = 0) (h₂ : T i i i i j = 0)
    (h₃ : T i i i j j = 0) (h₄ : T i i j j j = 0)
    (a b c d e : Axis) : T a b c d e = 0 :=
  flat_of_slice hs hn hi
    (vanish3 hc ((hs.tail i).second i) ((hs.tail i).third i) (hn i i) h₁ h₂ h₃ h₄)
    a b c d e

end BiWave

end Heat.Helmholtz.Rational
