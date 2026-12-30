module

public import Heat.Helmholtz.StiffCartesian

@[expose] public section

/-! The stored coordinates supply all coefficients, profile entries and root values. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}


lemma Bundle.const_eta (D : Bundle p) :
    const p D.eta = const p D.kappa * (const p D.nu - const p D.mu) := by
  funext x
  simp only [const,Bundle.eta,Cylinder.Spec.η,map_mul,map_sub,Pi.mul_apply,Pi.sub_apply]
  rfl

lemma Bundle.const_delta (D : Bundle p) :
    const p D.delta = const p D.offset * (const p D.sigma - const p D.nu) := by
  funext x
  simp only [const,Bundle.delta,Cylinder.Spec.δ,map_mul,map_sub,Pi.mul_apply,Pi.sub_apply]
  rfl

lemma visible (D : Bundle p) (z : ComplexBatch p) : Visible (state D z) D 7 := by
  have h₁ : Known (readAt p) (state D z) (const p D.mu) := Known.coord (s:=state D z) (freq 0)
  have h₂ : Known (readAt p) (state D z) (const p D.nu) := Known.coord (s:=state D z) (freq 1)
  have h₃ : Known (readAt p) (state D z) (const p D.sigma) := Known.coord (s:=state D z) (freq 2)
  refine ⟨le_rfl,label D z,fun j hj => Known.coord (s:=state D z) (height ⟨j,hj⟩),h₁,h₂,h₃,?_,?_⟩
  · rw [D.const_eta]
    exact (Known.coord (s:=state D z) (shear false)).mul (h₂.sub h₁)
  rw [D.const_delta]
  exact (Known.coord (s:=state D z) (shear true)).mul (h₃.sub h₂)

lemma reads (D : Bundle p) (z : ComplexBatch p) : Reads (state D z) z :=
  ⟨Known.coord (s:=state D z) (mark false),Known.coord (s:=state D z) (mark true)⟩

end Stiff

end Heat.Helmholtz.Rational
