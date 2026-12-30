module

public import Heat.Helmholtz.BiWaveRecover

@[expose] public section

/-! The transnormal bi-Helmholtz branch has at most four free line inputs. -/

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
variable {Ω : Type} {p : Ω → Point} {x : Ω}
  {D : Bundle p} {v : Ends Slot → ℝ}

def code (i j : Axis) : Fin 4 → Ends Slot :=
  ![(i,index i i i i),(i,index i i i j),(i,index i i j j),(i,index i j j j)]

def samples (D : Bundle p) (x : Ω) (i j : Axis) :
    SpaceAt (state D) x →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := v.val ∘ code i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma samples_injective (hn : normal D.R x ≠ 0) (hs : Separates (normal D.R x) i j)
    (hi : normal D.R x ⨯₃ axis i ≠ 0) : Function.Injective (samples D x i j) := by
  intro v w he
  have hv := sub_eq_zero.mpr he
  rw [←map_sub] at hv
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply determined (v-w).property hn
  exact determine (smooth (v-w).property) (kills (v-w).property hn) hi hs
    (congrFun hv 0) (congrFun hv 1) (congrFun hv 2) (congrFun hv 3)

theorem available (hn : normal D.R x ≠ 0) : Available (state D) 4 x := by
  obtain ⟨r,hr⟩ := direction hn
  obtain ⟨i,j,hs,hi⟩ := axes hn
  refine ⟨⟨r,sees hn hr⟩,?_⟩
  unfold Budget
  simpa using LinearMap.finrank_le_finrank_of_injective (samples_injective hn hs hi)

theorem menu (D : Bundle p) :
    ∃ L : Parametric.Menu (state D) 4,
      Parametric.Complete (state D) L (fun x => normal D.R x ≠ 0) := by
  obtain ⟨L,hL⟩ := Parametric.menu (state D) 4
  exact ⟨L,hL.weaken fun _ h => available h⟩

end BiWave

end Heat.Helmholtz.Rational
