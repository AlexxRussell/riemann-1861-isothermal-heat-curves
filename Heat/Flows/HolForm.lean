module

public import Heat.Flows.HolReal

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


def τ : Space := (1,0)
def xDir : Space := (0,e₁)
def yDir : Space := (0,e₂)

lemma expand (v : Space) : v = v.1 • τ + v.2 0 • xDir + v.2 1 • yDir := by
  apply Prod.ext
  · simp [τ,xDir,yDir]
  simpa [τ,xDir,yDir] using labels_decomp v.2

lemma linear (L : Space →L[ℝ] ℝ) (v : Space) :
    L v = v.1 * L τ + v.2 0 * L xDir + v.2 1 * L yDir := by
  conv_lhs => rw [expand v]
  rw [map_add,map_add,map_smul,map_smul,map_smul]
  rfl

lemma linear_ext {L M : Space →L[ℝ] ℝ}
    (ht : L τ = M τ) (hx : L xDir = M xDir) (hy : L yDir = M yDir) : L = M := by
  apply ContinuousLinearMap.ext
  intro v
  rw [linear L,linear M,ht,hx,hy]

lemma bilinear_ext {L : Space →L[ℝ] Space →L[ℝ] ℝ}
    (hx : L τ xDir = L xDir τ) (hy : L τ yDir = L yDir τ)
    (hz : L xDir yDir = L yDir xDir) : ∀ v w, L v w = L w v := by
  have h (v w) : L v w = v.1 * L τ w + v.2 0 * L xDir w + v.2 1 * L yDir w :=
    linear (L.flip w) v
  intro v w
  rw [h v w,h w v,linear (L τ) w,linear (L xDir) w,linear (L yDir) w,
    linear (L τ) v,linear (L xDir) v,linear (L yDir) v,hx,hy,hz]
  ring

def oneForm (c u : ℝ) (F : Profile) : Form := fun v =>
  J c u (F v.1) v.2 • ContinuousLinearMap.fst ℝ ℝ Labels -
  step e₂ (F v.1) v.2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ ℝ Labels)) +
  step e₁ (F v.1) v.2 • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
    (ContinuousLinearMap.snd ℝ ℝ Labels))

lemma form_eval (v w : Space) : oneForm c u F v w =
    J c u (F v.1) v.2*w.1 - step e₂ (F v.1) v.2*w.2 0 + step e₁ (F v.1) v.2*w.2 1 := rfl

@[simp] lemma form_τ (v : Space) : oneForm c u F v τ = J c u (F v.1) v.2 := by
  simp [form_eval,τ]

@[simp] lemma form_x (v : Space) : oneForm c u F v xDir = -step e₂ (F v.1) v.2 := by
  simp [form_eval,xDir,e₁]

@[simp] lemma form_y (v : Space) : oneForm c u F v yDir = step e₁ (F v.1) v.2 := by
  simp [form_eval,yDir,e₂]

lemma smooth_form (ho : IsOpen U) (hi : IsOpen I) (hf : Good U I F)
    (ht : t ∈ I) (hz : z ∈ U) : ContDiffAt ℝ ∞ (oneForm c u F) (t,z) :=
  (((J_good ho hi hf).joint t ht z hz).smul contDiffAt_const |>.sub
    (((hf.direction ho hi e₂).joint t ht z hz).smul contDiffAt_const)).add
    (((hf.direction ho hi e₁).joint t ht z hz).smul contDiffAt_const)

end Hol
end Heat.Flows
