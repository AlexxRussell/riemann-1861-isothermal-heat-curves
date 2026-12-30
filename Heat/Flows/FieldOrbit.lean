module

public import Heat.Flows.FieldCycle
public import Heat.Flows.FiniteFlow

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

open scoped ContDiff
variable {S : Submodule ℝ (core ho E)} {n : ℕ}
    (e : S ≃ₗ[ℝ] Coeff n) (hs : ∀ y ∈ S, generator ho E y ∈ S)

/-- Coordinates for a single finite invariant subspace. The full
space of admissible profiles can have infinite dimension. -/
def mat : Coeff n →L[ℝ] Coeff n :=
  LinearMap.toContinuousLinearMap
    (e.toLinearMap.comp (((generator ho E).restrict hs).comp e.symm.toLinearMap))

lemma mat_apply (v : Coeff n) :
    (e.symm (mat e hs v)).val = generator ho E (e.symm v).val :=
  congrArg Subtype.val (e.symm_apply_apply _)

def profile : Coeff n →ₗ[ℝ] Scalar :=
  (extend B).comp ((core ho E).subtype.comp (S.subtype.comp e.symm.toLinearMap))

lemma profile_at (v : Coeff n) (x : B) :
    profile e v x = (e.symm v).val.val x := extend_mem _ x.property

lemma profile_stable (v : Coeff n) :
    stable B E (profile e v) := core_stable _

lemma profile_lap (v : Coeff n) {x : Point} (hx : x ∈ B) :
    laplacian (profile e v) x = profile e (mat e hs v) x := by
  rw [profile_at e _ ⟨x,hx⟩,mat_apply]
  rfl

def trajectory (v : Coeff n) (t : ℝ) : Scalar :=
  profile e (evolve (mat e hs) v t)

lemma profile_sum (w : Coeff n) (x : Point) :
    profile e w x = ∑ i, w i * profile e (Pi.single i 1) x := by
  conv_lhs => rw [pi_eq_sum_univ' w,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

lemma trajectory_analytic (v : Coeff n) (t : ℝ)
    {x : Point} (hx : x ∈ B) : AnalyticAt ℝ (Function.uncurry (trajectory e hs v)) (t,x) := by
  let W := evolve (mat e hs) v
  have he : Function.uncurry (trajectory e hs v) =
      fun z : ℝ × Point => ∑ i, W z.1 i * profile e (Pi.single i 1) z.2 :=
    funext fun z => profile_sum e _ _
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro i _
  have hw : ContDiffAt ℝ ω (fun z : ℝ × Point => W z.1 i) (t,x) :=
    (contDiffAt_pi.mp (show ContDiffAt ℝ ω W t from
      (evolve_analytic _ _ _).contDiffAt) i).comp (t,x) contDiffAt_fst
  have hf : ContDiffAt ℝ ω (fun z : ℝ × Point => profile e (Pi.single i 1) z.2) (t,x) :=
    ((profile_stable e _).spatial.1 x hx).contDiffAt.comp (t,x) contDiffAt_snd
  exact hw.analyticAt.mul hf.analyticAt

lemma trajectory_caloric (v : Coeff n) (I : Set ℝ) :
    CaloricOn B I (trajectory e hs v) := by
  intro t _ x hx
  refine ⟨((profile_stable e _).spatial.1 _ hx).contDiffAt,?_⟩
  let L := LinearMap.toContinuousLinearMap
    ((LinearMap.proj x : Scalar →ₗ[ℝ] ℝ).comp (profile e))
  unfold trajectory
  rw [profile_lap e hs _ hx]
  exact L.hasFDerivAt.comp_hasDerivAt t (evolve_deriv _ _ _)

theorem trajectory_solves (v : Coeff n) (hi : IsOpen I) :
    solves B E I (trajectory e hs v) :=
  ⟨(trajectory_caloric e hs v I).classical ho hi (fun t _ _ hx => (trajectory_analytic e hs v t hx).contDiffAt),
    fun _ _ => (profile_stable e _).spatial.2⟩


end Fields
end Heat.Flows
