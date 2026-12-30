module

public import Heat.Helmholtz.ConicSeparate

@[expose] public section

/-! Real linearity of the moment pairing and its complexification. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Complex

variable {p : Point} {d n : ℕ} {f g : germs p} {H G : Fin 3 → germs p}

lemma moment_smul (d : ℕ) (r : ℝ) (f : germs p) (i : ℕ) :
    moment d (r • f) i = (r:ℂ)*moment d f i := by
  induction d generalizing f i with
  | zero => simp [moment,ev,Line.scalar]
  | succ d ih =>
    rw [moment,moment]
    simp only [dx,dy,dz,smul_diff,ih]
    split
    · ring
    split
    · rfl
    ring

lemma form_smul (d : ℕ) (r : ℝ) (f : germs p) (P : RingC) :
    form d (r • f) P = r • form d f P := by
  simp only [form_eq,moment_smul,Complex.real_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def project (p : Point) (d : ℕ) : (Fin 3 → germs p) →ₗ[ℝ] Dual where
  toFun := pairing d
  map_add' H G := by
    apply LinearMap.ext
    intro W
    simp [pairing_apply,form_add,Finset.sum_add_distrib]
  map_smul' r H := by
    apply LinearMap.ext
    intro W
    simp only [pairing_apply,Pi.smul_apply,form_smul,LinearMap.smul_apply,
      RingHom.id_apply,Finset.smul_sum]

lemma project_apply (d : ℕ) (H : Fin 3 → germs p) : project p d H = pairing d H := rfl

lemma pairing_vanish (h : ∀ i, H i ∈ vanish p d) : pairing d H = 0 := by
  apply LinearMap.ext
  intro W
  simp [pairing_apply,form_zero (h _)]

lemma Tests.combine {R : ℕ → Row} {L K : Dual} (hl : Tests d R L) (hk : Tests d R K)
    (c : ℂ) : Tests d R (L + c • K) := by
  intro j hj P hp
  rw [LinearMap.add_apply,LinearMap.smul_apply,hl j hj P hp,hk j hj P hp,smul_zero,zero_add]

lemma Reads.combine {S : Set Row} {L K : Dual} (hl : Reads S L) (hk : Reads S K)
    (c : ℂ) : Reads S (L + c • K) := by
  intro U hu P hp
  rw [LinearMap.add_apply,LinearMap.smul_apply,hl U hu P hp,hk U hu P hp,smul_zero,zero_add]

end Heat.Helmholtz.Conic
