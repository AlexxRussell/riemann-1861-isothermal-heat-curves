module

public import Heat.Flows.ShearSpatialChoice

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

def coefficients (o : Point) (v : Point) : Vec (Frac o) := fun j => Null.C o (v j)

lemma constant_vector {w : Vec (Frac o)} (hw : ∀ i j, (space o).dir i (w j) = 0) :
    ∃ v : Point, w = coefficients o v := by
  have hc (j : Fin 3) : ∃ t : ℝ, w j = Null.C o t :=
    Null.constant (hw 0 j) (hw 1 j) (hw 2 j)
  choose v hv using hc
  exact ⟨v,funext hv⟩

lemma axis_dir (i : Fin 3) (x : Frac o) :
    (space o).grad x i = Null.dir (axis i) x := rfl

lemma direction_germ (v : Point) (hf : AnalyticAt ℝ f o) :
    (space o).walk (coefficients o v) (germ hf) = germ (anaD hf v) := by
  simp only [Space.walk_apply,coefficients,dotProduct,Fin.sum_univ_three,axis_dir,
    Null.dir_germ,Null.germ_scale,germ_add,germ_eq]
  filter_upwards [hf.eventually_analyticAt] with y hy
  simp only [Pi.add_apply,Pi.mul_apply,Null.D_axis hy,D_grad v hy,dot₃]
  ring

end Spatial

end Moving
end Heat.Flows
