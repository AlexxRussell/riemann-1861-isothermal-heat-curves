module

public import Heat.Helmholtz.BiWaveRecord

@[expose] public section

/-! The fifth tensor determines the entire variation. A single transverse line detects it. -/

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

lemma canonical_slot (w : Stack 4) (h : ¬ w.1.val < 4) :
    ∃ j k l m, spatial w = index j k l m := by
  rcases w with ⟨⟨n,hn⟩,w⟩
  change ¬ n < 4 at h
  have he : n = 4 := by omega
  subst n
  have hh : w = ![w 0,w 1,w 2,w 3] := funext fun j => by fin_cases j <;> rfl
  exact ⟨w 3,w 2,w 1,w 0,congrArg (fun t => spatial (slot t le_rfl)) hh⟩

lemma determined (hv : v ∈ SpaceAt (state D) x) (hn : normal D.R x ≠ 0)
    (hz : ∀ i j k l m, tensor v i j k l m = 0) : v = 0 := by
  have h : Probe (readAt p) (state D) (slopes (state D)) x v := hv
  have hzero (i a) (ha : Known (readAt p) (state D) (d i (state D a))) :
      v (i,a) = 0 := h.kill ha (Lead.variable (i,a))
  funext ⟨i,w⟩
  rcases w with j|w|j
  · exact hzero _ _ ((knownLabel _ _ 1).lower i).base
  · by_cases hw : w.1.val < 4
    · exact hzero _ _ (stack_lower (knownR D) w hw i)
    obtain ⟨j,k,l,m,he⟩ := canonical_slot w hw
    change v (i,spatial w) = 0
    rw [he]
    exact hz _ _ _ _ _
  by_cases hj : j = 3
  · subst j
    exact congrFun ((forced hv).profile (smooth hv) hn) i
  exact hzero _ _ (knownWLow _ hj _)

lemma sees (hn : normal D.R x ≠ 0) {r : ℤ} (hr : normal D.R x ⨯₃ ray r ≠ 0) :
    Injects (state D) x r := by
  intro v hv he
  have hs := smooth hv
  apply determined hv hn
  refine vanishes hr hs (kills hv hn) (fun i j k l => ?_)
  have hl : ray r ⬝ᵥ (fun m => tensor v m j k l i) = 0 := by
    simpa only [ray,dotProduct,Fin.sum_univ_three,Matrix.cons_val,one_mul,zero_mul,add_zero,
      tensor,eye,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
      using he (index j k l i)
  convert hl using 2
  exact funext fun m => hs.swap _ _ _ _ _

end BiWave

end Heat.Helmholtz.Rational
