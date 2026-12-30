module

public import Heat.Flows.JetBase

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}


/-- The ambient variables are independent continuous functions.
These linear conditions impose spatial differentiation, heat
evolution on every derivative, and the prescribed identifications. -/
structure Equations (E : Point → Point → Prop) (F : Ambient B I) : Prop where
  dx : ∀ l, ∀ t ∈ I, ∀ x ∈ B, HasFDerivAt (recover (F l) t) (recover (spatial F l) t x) x
  dt : ∀ l, ∀ t ∈ I, ∀ x ∈ B, HasDerivAt (fun s => recover (F l) s x) (recover (temporal F l) t x) t
  desc : ∀ t ∈ I, descends B E (recover (F []) t)

def Recorded (F : Ambient B I) (u : ℝ → Scalar) :=
  ∀ l, ∀ t ∈ I, EqOn (recover (F l) t) (spatialJet l u t) B

lemma exists_record (ho : IsOpen B) (hi : IsOpen I) (hu : ClassicalOn B I u) :
    ∃ F : Ambient B I, Recorded F u := by
  have hc (l : Word) : Continuous (fun z : I × B => spatialJet l u z.1 z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((hu.spatialJet_solution ho hi l).field _ z.1.property _ z.2.property).comp
      (f := fun z : I × B => (z.1.val,z.2.val)) (by fun_prop)
  exact ⟨fun l => ⟨_,hc l⟩,fun _ _ ht _ hx => recover_mem _ ht hx⟩

variable {F : Ambient B I}

lemma Recorded.spatial (h : Recorded F u) (ht : t ∈ I) (hx : x ∈ B) (l : Word) :
    recover (JetSpace.spatial F l) t x = rows (gradient (spatialJet l u t) x) := by
  rw [recover_mem _ ht hx]
  change rows (fun i => F (i::l) (⟨t,ht⟩,⟨x,hx⟩)) = _
  apply congrArg rows
  funext i
  exact (recover_mem (F (i::l)) ht hx).symm.trans (h (i::l) _ ht hx)

lemma Recorded.temporal (h : Recorded F u) (ht : t ∈ I) (hx : x ∈ B) (l : Word) :
    recover (JetSpace.temporal F l) t x = laplacian (spatialJet l u t) x := by
  have he (i : Fin 3) : F (i::i::l) (⟨t,ht⟩,⟨x,hx⟩) =
      coordinate i (coordinate i (spatialJet l u t)) x :=
    (recover_mem _ ht hx).symm.trans (h (i::i::l) _ ht hx)
  rw [recover_mem _ ht hx]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (he 0) (he 1)) (he 2)

theorem Recorded.implies (h : Recorded F u) (ho : IsOpen B) (hi : IsOpen I)
    (hu : solves B E I u) : Equations E F := by
  constructor
  · intro l t ht x hx
    have hf := ((hu.1.spatialJet_solution ho hi l).heat t ht x hx).1.differentiableAt (by decide)
    have hd : fderiv ℝ (spatialJet l u t) x = rows (gradient (spatialJet l u t) x) :=
      ContinuousLinearMap.ext (derivative_dot hf)
    rw [h.spatial ht hx,←hd]
    exact hf.hasFDerivAt.congr_of_eventuallyEq ((h l t ht).eventuallyEq_of_mem (ho.mem_nhds hx))
  · intro l t ht x hx
    rw [h.temporal ht hx]
    exact ((hu.1.spatialJet_solution ho hi l).heat t ht x hx).2.congr_of_eventuallyEq
      ((hi.eventually_mem ht).mono fun s hs => h l s hs hx)
  intro t ht x hx y hy he
  rw [h [] t ht hx,h [] t ht hy]
  exact hu.2 t ht x hx y hy he

end JetSpace
end Heat.Flows
