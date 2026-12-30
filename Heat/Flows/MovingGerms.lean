module

public import Heat.Flows.MovingTheorem
public import Heat.Helmholtz.NullBridge
public import Heat.Helmholtz.Proportional

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s p d q c f : Scalar}

def cartesian (D : Fin 3 → K → K)
    (hz : ∀ i, D i 0 = 0)
    (ha : ∀ i a b, D i (a+b) = D i a + D i b)
    (hm : ∀ i a b, D i (a*b) = D i a*b+a*D i b)
    (hc : ∀ i j x, D i (D j x) = D j (D i x)) : Space K where
  dir i :=
    let g : K →+ K := { toFun := D i, map_zero' := hz i, map_add' := ha i }
    Derivation.mk' g.toIntLinearMap (fun a b => by
      change D i (a*b) = a • D i b + b • D i a
      rw [hm,smul_eq_mul,smul_eq_mul]
      ring)
  comm := hc

def space (o : Point) : Space (Frac o) :=
  cartesian (fun i => Null.dir (axis i)) (fun _ => Null.dir_zero _)
    (fun _ => Null.dir_add _) (fun _ => Null.dir_mul _) (fun _ _ => Null.dir_comm _ _)

lemma dot (a b : Frac o) : (space o).grad a ⬝ᵥ (space o).grad b = Null.G a b := by
  rw [dotProduct,Fin.sum_univ_three]
  rfl

lemma fibre (a b f : Frac o) : (space o).fibre a b f = Null.T a b f := by
  rw [Space.fibre,cross_apply,dotProduct,Fin.sum_univ_three]
  rfl

lemma lap (a : Frac o) : (space o).lap a = Null.lap a := by
  rw [Space.lap,Space.div,Fin.sum_univ_three]
  rfl

lemma laplacian_germ (hf : AnalyticAt ℝ f o) :
    (space o).lap (germ hf) = germ (Fiber.anaLap hf) := by
  simp only [lap,Null.lap,Null.X,Null.Y,Null.Z,Null.dir_germ,germ_add,germ_eq]
  filter_upwards [hf.eventually_analyticAt] with z hz
  simpa only [Pi.add_apply,Null.D_axis₂ hz] using (lap_trace hz).symm

end Spatial

end Moving
end Heat.Flows
