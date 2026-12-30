module

public import Heat.Flows.Form

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Two successive derivatives along the quadratic intersection.
In the middle entry we keep both mixed terms. -/

namespace Quadratic

def first (A B : Mat) (u v : Point) : Point :=
  let t := u ⨯₃ v
  ![u ⬝ᵥ A *ᵥ t, u ⬝ᵥ B *ᵥ t + v ⬝ᵥ A *ᵥ t, v ⬝ᵥ B *ᵥ t]

def second (A B : Mat) (u v : Point) : Point :=
  let t := u ⨯₃ v
  let r := A *ᵥ t
  let s := B *ᵥ t
  let d := (r ⨯₃ v) + (u ⨯₃ s)
  ![r ⬝ᵥ r + u ⬝ᵥ A *ᵥ d,
    r ⬝ᵥ s + u ⬝ᵥ B *ᵥ d + (s ⬝ᵥ r + v ⬝ᵥ A *ᵥ d),
    s ⬝ᵥ s + v ⬝ᵥ B *ᵥ d]

def wedge (A B : Mat) (u v : Point) : Point := first A B u v ⨯₃ second A B u v

def scaleGram (u : Point) : Point := ![8*u 0,4*u 1,8*u 2]

lemma scaleDerivative {f : ℝ → Point} {u : Point} {t : ℝ}
    (h : HasDerivAt f u t) : HasDerivAt (scaleGram ∘ f) (scaleGram u) t := by
  rw [hasDerivAt_pi] at h
  exact Vec.triple ((h 0).const_mul 8) ((h 1).const_mul 4) ((h 2).const_mul 8)

lemma scaleCross {u v : Point} (h : scaleGram u ⨯₃ scaleGram v = 0) :
    u ⨯₃ v = 0 := by
  have he (i : Fin 3) := congrFun h i
  funext i
  specialize he i
  fin_cases i <;> simp [scaleGram,cross_apply] at he ⊢
  · linarith only [he]
  · linarith only [he]
  · linarith only [he]

namespace Form

variable (f g : Form) {n : WithTop ℕ∞}

def tangent (x : Point) := f.U x ⨯₃ g.U x
def D (x : Point) := first f.A g.A (f.U x) (g.U x)
def DD (x : Point) := second f.A g.A (f.U x) (g.U x)
def W (x : Point) := wedge f.A g.A (f.U x) (g.U x)

lemma smoothTangent : ContDiff ℝ n (tangent f g) := Vec.smooth_cross f.smoothU g.smoothU

lemma smoothD : ContDiff ℝ n (D f g) :=
  Vec.smooth_triple (Vec.smooth_dot f.smoothU (Vec.smooth_mul _ (smoothTangent f g)))
    ((Vec.smooth_dot f.smoothU (Vec.smooth_mul _ (smoothTangent f g))).add
      (Vec.smooth_dot g.smoothU (Vec.smooth_mul _ (smoothTangent f g))))
    (Vec.smooth_dot g.smoothU (Vec.smooth_mul _ (smoothTangent f g)))

lemma smoothDD : ContDiff ℝ n (DD f g) := by
  have r := Vec.smooth_mul f.A (smoothTangent (n := n) f g)
  have s := Vec.smooth_mul g.A (smoothTangent (n := n) f g)
  have d := (Vec.smooth_cross r g.smoothU).add (Vec.smooth_cross f.smoothU s)
  have l := Vec.smooth_mul f.A d
  have m := Vec.smooth_mul g.A d
  exact Vec.smooth_triple
    ((Vec.smooth_dot r r).add (Vec.smooth_dot f.smoothU l))
    (((Vec.smooth_dot r s).add (Vec.smooth_dot f.smoothU m)).add
      ((Vec.smooth_dot s r).add (Vec.smooth_dot g.smoothU l)))
    ((Vec.smooth_dot s s).add (Vec.smooth_dot g.smoothU m))

lemma smoothW : ContDiff ℝ n (W f g) := Vec.smooth_cross (smoothD f g) (smoothDD f g)


lemma tangent_eq (x : Point) :
    gradient f.value x ⨯₃ gradient g.value x = (4:ℝ) • tangent f g x := by
  rw [f.grad,g.grad]
  simp only [map_smul,LinearMap.smul_apply,smul_smul,tangent]
  norm_num

lemma gram_eq : gram f.value g.value =
    fun x => ![4*(f.U x ⬝ᵥ f.U x),4*(f.U x ⬝ᵥ g.U x),4*(g.U x ⬝ᵥ g.U x)] := by
  funext x
  rw [gram,f.grad,g.grad]
  apply three_coords <;> simp only [Matrix.cons_val,smul_dotProduct,dotProduct_smul,
    smul_eq_mul] <;> ring

lemma gram_smooth : ContDiff ℝ n (gram f.value g.value) := by
  rw [gram_eq]
  exact Vec.smooth_triple (contDiff_const.mul (Vec.smooth_dot f.smoothU f.smoothU))
    (contDiff_const.mul (Vec.smooth_dot f.smoothU g.smoothU))
    (contDiff_const.mul (Vec.smooth_dot g.smoothU g.smoothU))

lemma derivativeG {γ : ℝ → Point} (h : HasDerivAt γ (tangent f g (γ 0)) 0) :
    HasDerivAt (gram f.value g.value ∘ γ) (scaleGram (D f g (γ 0))) 0 := by
  rw [gram_eq]
  have r := f.du h
  have s := g.du h
  apply (Vec.triple ((Vec.dot r r).const_mul 4) ((Vec.dot r s).const_mul 4)
    ((Vec.dot s s).const_mul 4)).congr_deriv
  apply three_coords <;> simp only [scaleGram,D,first,Matrix.cons_val,tangent]
  · rw [dotProduct_comm (f.A *ᵥ _)]
    ring
  · rw [dotProduct_comm (f.A *ᵥ _)]
    ring
  · rw [dotProduct_comm (g.A *ᵥ _)]
    ring

lemma derivativeD {γ : ℝ → Point} (h : HasDerivAt γ (tangent f g (γ 0)) 0) :
    HasDerivAt (D f g ∘ γ) (DD f g (γ 0)) 0 := by
  have r := f.du h
  have s := g.du h
  have l := Vec.mul f.A (Vec.cross r s)
  have m := Vec.mul g.A (Vec.cross r s)
  exact Vec.triple (Vec.dot r l) ((Vec.dot r m).fun_add (Vec.dot s l)) (Vec.dot s m)

end Form
end Quadratic
end Heat.Flows
