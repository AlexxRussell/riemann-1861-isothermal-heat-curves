module

public import Heat.Flows.HolCompatibility

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}


def Primitive (U : Set Labels) (I : Set ℝ) (c u : ℝ) (F : Profile) (h : Space → ℝ) : Prop :=
  ∀ p ∈ I ×ˢ U, HasFDerivAt h (oneForm c u F p) p

lemma Primitive.smooth (hh : Primitive U I c u F h) (ho : IsOpen U) (hi : IsOpen I)
    (hf : Good U I F) : ContDiffOn ℝ ∞ h (I ×ˢ U) := by
  apply (contDiffOn_infty_iff_fderiv_of_isOpen (hi.prod ho)).mpr
  refine ⟨fun _ hp => (hh _ hp).differentiableAt.differentiableWithinAt,?_⟩
  have hd : ContDiffOn ℝ ∞ (oneForm c u F) (I ×ˢ U) :=
    fun _ hp => (smooth_form ho hi hf hp.1 hp.2).contDiffWithinAt
  exact hd.congr fun _ hp => (hh _ hp).fderiv

lemma Primitive.spatial (hh : Primitive U I c u F h) (ht : t ∈ I) (hz : z ∈ U) :
    DifferentiableAt ℝ (fun y => h (t,y)) z ∧ CR (F t) (fun y => h (t,y)) z := by
  have hd := (hh (t,z) ⟨ht,hz⟩).comp z (hasFDerivAt_prodMk_right t z)
  refine ⟨hd.differentiableAt,?_⟩
  have he (v : Labels) : step v (fun y => h (t,y)) z = oneForm c u F (t,z) (0,v) :=
    DFunLike.congr_fun hd.fderiv v
  rw [CR,he,he]
  exact ⟨form_x (t,z),form_y (t,z)⟩

lemma Primitive.time (hh : Primitive U I c u F h) (ht : t ∈ I) (hz : z ∈ U) :
    HasDerivAt (fun s => h (s,z)) (J c u (F t) z) t := by
  have hp := (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have hd := (hh (t,z) ⟨ht,hz⟩).comp_hasDerivAt t hp
  exact hd.congr_deriv (form_τ (t,z))

theorem primitive_normalized (hm : Model a b r s d A)
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ x ∈ B, regular a b x)
    (hi : IsOpen I) (hj : IsPreconnected I)
    (hf : Good (pair a b '' B) I F) (he : RealHeat (pair a b '' B) I c u F) (p : Space) :
    ∃ h, Primitive (pair a b '' B) I c u F h ∧ h p = 0 := by
  have hb := labels_open ho (fun _ _ => hm.first.smooth.contDiffAt)
    (fun _ _ => hm.second.smooth.contDiffAt) hr
  obtain ⟨g,hg⟩ := exact_form (D := oneForm c u F) hm ho hc hr hi hj
    (fun _ hp => closed hb hi hf he hp.1 hp.2)
  exact ⟨fun l => g l - g p,fun l hl => (hg l hl).sub_const _,sub_self _⟩

end Hol
end Heat.Flows
