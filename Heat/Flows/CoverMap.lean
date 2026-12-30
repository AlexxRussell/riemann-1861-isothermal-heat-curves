module

public import Heat.Flows.Sheets
public import Heat.Flows.CoverBase
public import Heat.Flows.Relabel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cover

def a (x : Point) := exp (p x) * cos (angle (z x))
def b (x : Point) := exp (p x) * sin (angle (z x))

lemma derivatives (x : Point) :
    gradient a x = a x • gradient p x + (-(b x * rate (z x))) • gradient z x ∧
    gradient b x = b x • gradient p x + (a x * rate (z x)) • gradient z x := by
  have h (i : Fin 3) := partial_exists (Separation.mode_a.1.differentiable (by decide)) i x
  have k (i : Fin 3) := (angle_deriv _).comp (x i)
    (partial_exists (harmonic_z.1.differentiable (by decide)) i x)
  constructor
  · funext i
    apply coordinate_of_deriv
    apply ((h i).exp.mul (k i).cos).congr_deriv
    simp only [Function.update_eq_self,Function.comp_apply,a,b,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,p,gradient]
    ring
  · funext i
    apply coordinate_of_deriv
    apply ((h i).exp.mul (k i).sin).congr_deriv
    simp only [Function.update_eq_self,Function.comp_apply,a,b,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,p,gradient]
    ring

lemma radius (x : Point) : a x ^ 2 + b x ^ 2 = exp (p x)^2 := by
  unfold a b
  linear_combination exp (p x)^2 * sin_sq_add_cos_sq (angle (z x))

lemma det (x : Point) :
    a x * (a x * rate (z x)) - -(b x * rate (z x)) * b x ≠ 0 := by
  rw [show a x * (a x * rate (z x)) - -(b x * rate (z x)) * b x =
    (a x^2 + b x^2) * rate (z x) by ring,radius]
  exact mul_ne_zero (pow_ne_zero 2 (exp_pos _).ne') (rate_pos _).ne'

theorem submersion (x : Point) : regular a b x :=
  (regular_transform (derivatives x).1 (derivatives x).2).mpr ⟨det x,base_regular x⟩

variable {B : Set Point} {x y : Point}

lemma projects (hy : y ∈ fibre p z B x) : y ∈ fibre a b B x := by
  refine ⟨hy.1,?_,?_⟩ <;> simp only [a,b,hy.2.1,hy.2.2]

lemma lifts (hy : y ∈ fibre a b B x) :
    p y = p x ∧ cos (angle (z y)) = cos (angle (z x)) := by
  have he : exp (p y)^2 = exp (p x)^2 := by
    rw [← radius,← radius,hy.2.1,hy.2.2]
  have hh := (sq_eq_sq₀ (exp_pos _).le (exp_pos _).le).mp he
  refine ⟨exp_injective hh,?_⟩
  have ha := hy.2.1
  unfold a at ha
  rw [hh] at ha
  exact mul_left_cancel₀ (exp_pos _).ne' ha


theorem same_arc (hx : x ∈ B) :
    connectedComponentIn (fibre a b B x) x = connectedComponentIn (fibre p z B x) x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ fun _ hy => projects hy)
  have hm := mem_connectedComponentIn (self_mem_fibre hx a b)
  have hc := isPreconnected_connectedComponentIn (F := fibre a b B x) (x := x)
  apply hc.subset_connectedComponentIn hm
  intro y hy
  have hh := connectedComponentIn_subset _ _ hy
  refine ⟨hh.1,(lifts hh).1,?_⟩
  have hs : StrictMono angle := strictMono_of_deriv_pos fun w => by
    rw [(angle_deriv _).deriv]
    exact rate_pos _
  apply hs.injective
  exact constant_of_cos (f := angle ∘ z) hc (angle_smooth.continuous.comp (continuous_apply 2))
    (fun _ hu => (lifts (connectedComponentIn_subset _ _ hu)).2) hy hm

theorem rank_two (ho : IsOpen B) (hx : x ∈ B) : arcRank a b B x = 2 := by
  rw [← (base_ranks ho hx).1]
  unfold arcRank
  rw [same_arc hx]
  apply rank_transform (det x)
  · intro y hy
    have hh := connectedComponentIn_subset _ _ hy
    have hk := projects hh
    simpa only [hk.2.1,hk.2.2,hh.2.2] using (derivatives y).1
  · intro y hy
    have hh := connectedComponentIn_subset _ _ hy
    have hk := projects hh
    simpa only [hk.2.1,hk.2.2,hh.2.2] using (derivatives y).2

end Cover
end Heat.Flows
