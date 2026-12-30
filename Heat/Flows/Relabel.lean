module

public import Heat.Flows.Quadratic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Congruence by an invertible change of labels preserves the affine
dimension of the Gram curve. The Jacobian need only be fixed on the
particular set being compared. -/

def gramAction (r s u v : ℝ) : Point →ₗ[ℝ] Point where
  toFun w :=
    ![r^2*w 0 + 2*r*s*w 1 + s^2*w 2,
      r*u*w 0 + (r*v+s*u)*w 1 + s*v*w 2,
      u^2*w 0 + 2*u*v*w 1 + v^2*w 2]
  map_add' x y := by
    apply Quadratic.three_coords <;> simp only [Pi.add_apply,Matrix.cons_val] <;> ring
  map_smul' k x := by
    apply Quadratic.three_coords <;>
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val] <;> ring

variable {r s u v : ℝ} {a b c d : Scalar} {p : Point} {B : Set Point}

theorem gramAction_inj (h : r*v-s*u ≠ 0) : Function.Injective (gramAction r s u v) := by
  have hi (w : Point) :
      gramAction v (-s) (-u) r (gramAction r s u v w) = (r*v-s*u)^2 • w := by
    apply Quadratic.three_coords <;>
      simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val,
        Pi.smul_apply,smul_eq_mul] <;> ring
  intro x y he
  have hx := congrArg (gramAction v (-s) (-u) r) he
  rw [hi,hi] at hx
  exact smul_right_injective _ (pow_ne_zero 2 h) hx

theorem gram_transform (ha : gradient c p = r • gradient a p + s • gradient b p)
    (hb : gradient d p = u • gradient a p + v • gradient b p) :
    gram c d p = gramAction r s u v (gram a b p) := by
  rw [gram,gram,ha,hb]
  apply Quadratic.three_coords <;>
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val,dot₃,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;> ring

lemma cross_change (x y : Point) (r s u v : ℝ) :
    (r • x + s • y) ⨯₃ (u • x + v • y) = (r*v-s*u) • (x ⨯₃ y) := by
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,smul_zero,
    zero_add,add_zero,smul_smul]
  rw [← cross_anticomm x y]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
  ring

theorem regular_transform (ha : gradient c p = r • gradient a p + s • gradient b p)
    (hb : gradient d p = u • gradient a p + v • gradient b p) :
    regular c d p ↔ r*v-s*u ≠ 0 ∧ regular a b p := by
  unfold regular
  rw [ha,hb,cross_change,ne_eq,smul_eq_zero,not_or]

theorem rank_transform (hne : r*v-s*u ≠ 0)
    (ha : ∀ p ∈ B, gradient c p = r • gradient a p + s • gradient b p)
    (hb : ∀ p ∈ B, gradient d p = u • gradient a p + v • gradient b p) :
    rankOn c d B = rankOn a b B := by
  let L := gramAction r s u v
  have him : gram c d '' B = L.toAffineMap '' (gram a b '' B) := by
    rw [image_image]
    exact image_congr (fun x hx => gram_transform (ha x hx) (hb x hx))
  unfold rankOn
  rw [him,← AffineMap.map_vectorSpan]
  exact congrArg (1 + ·) (Submodule.equivMapOfInjective L (gramAction_inj hne) _).finrank_eq.symm

theorem change_ranks (hne : r*v-s*u ≠ 0)
    (hf : fibre c d B p = fibre a b B p)
    (ha : ∀ x ∈ fibre a b B p, gradient c x = r • gradient a x + s • gradient b x)
    (hb : ∀ x ∈ fibre a b B p, gradient d x = u • gradient a x + v • gradient b x) :
    arcRank c d B p = arcRank a b B p ∧ globalRank c d B p = globalRank a b B p := by
  unfold arcRank globalRank
  rw [hf]
  exact ⟨rank_transform hne
    (fun x hx => ha x (connectedComponentIn_subset _ _ hx))
    (fun x hx => hb x (connectedComponentIn_subset _ _ hx)),rank_transform hne ha hb⟩

end Heat.Flows
