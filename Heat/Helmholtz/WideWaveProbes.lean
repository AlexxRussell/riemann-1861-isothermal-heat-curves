module

public import Heat.Helmholtz.WideWaveModulo

@[expose] public section

/-! Complexifying the admissible real variations gives complex readings on a space of dimension eighteen. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
variable {R : Rows} {M : Type} [AddCommGroup M] [Module ℝ M]
  {A B : M →ₗ[ℝ] germs p}
open Conic (Sound separate form_smul)
open Complex (I)

structure Probes (R : Rows) (A B : M →ₗ[ℝ] germs p) : Prop where
  left : ∀ x, Conic.Sound 6 (A x)
  right : ∀ x, Conic.Sound 6 (B x)
  faithful : ∀ x, A x ∈ vanish p 6 → B x ∈ vanish p 6 → x = 0
  solves : ∀ x, Solves R (Conic.form 6 (A x)) (Conic.form 6 (B x))

def readout (A B : M →ₗ[ℝ] germs p) (x : M) : Module.Dual ℂ Tests where
  toFun Z := Conic.form 6 (A x) Z.1.val + Conic.form 6 (B x) Z.2.val
  map_add' Z W := by simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]; abel
  map_smul' t Z := by simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,
    map_smul,smul_add,RingHom.id_apply]

lemma Probes.mem (h : Probes R A B) (x) : readout A B x ∈ residual R := by
  rw [residual, Submodule.mem_dualAnnihilator]
  rintro _ ⟨U,rfl⟩
  exact (h.solves x).combine (part_bound U.1) (part_bound U.2)

def joint (h : Probes R A B) : (M × M) →ₗ[ℝ] residual R where
  toFun x := ⟨readout A B x.1 + I • readout A B x.2, (residual R).add_mem (h.mem _)
    ((residual R).smul_mem I (h.mem _))⟩
  map_add' x y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro Z
    simp [readout,Conic.form_add]
    ring
  map_smul' t x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro Z
    simp [readout,Conic.form_smul,Complex.real_smul]
    ring

end WideWave

end Heat.Helmholtz.Rational
