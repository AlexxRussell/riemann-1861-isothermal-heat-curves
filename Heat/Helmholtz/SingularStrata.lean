module

public import Heat.Helmholtz.SingularEvaluate

@[expose] public section

/-! On a dense open subpatch a vanishing pointwise anisotropy represents a genuine identity. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {P : Point → Prop} {A B : Stalk P} {U V : Bundle P}

variable {X : ∀ p, P p → Model p}

def det {p : Point} (X : Model p) := X.U 0 0 - X.V 0 0 ^ 2

structure Ordinary {p : Point} (X : Model p) : Prop where
  rank : Stable (det X)
  primary : isotropic X → IsRound X (principal X)
  secondary : exceptional X → IsRound X (corrected X)

variable {F : ∀ {p}, Model p → Surface p}

lemma Smooth.strata (h : Smooth X) (hf : ShapeSmooth X (@F)) :
    Ground P fun p hp => Evaluated (X p hp) (F (X p hp)) →
      IsRound (X p hp) (F (X p hp)) := by
  apply ((h.diagTest hf).stable.and (h.mixedTest hf).stable).imp
  intro x hx hk he
  exact ⟨hk.1.resolve_right (not_not.mpr he.1),hk.2.resolve_right (not_not.mpr he.2)⟩

lemma Smooth.ordinary (h : Smooth X) : Ground P fun p hp => Ordinary (X p hp) := by
  apply (h.det.stable.and ((h.strata h.principal).and (h.strata h.corrected))).imp
  intro x hx hk
  exact ⟨hk.1,fun e => hk.2.1 ((evaluated_first _).mpr e),
    fun e => hk.2.2 ((evaluated_last _).mpr e)⟩

end Heat.Helmholtz.Singular
