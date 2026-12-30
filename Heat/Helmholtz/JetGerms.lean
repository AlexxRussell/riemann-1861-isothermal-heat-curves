module

public import Heat.Helmholtz.JetSolution

@[expose] public section

/-! The fourth spatial jet and sixth profile jet determine both analytic germs under the binary symbol test. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


lemma profile_eq (G : ℝ → ℝ) (j : ℕ) : profile j G = iteratedDeriv j G := by
  induction j with
  | zero => rw [profile,iteratedDeriv_zero]
  | succ j ih => rw [profile,iteratedDeriv_succ,ih]

def Agree (r t : Scalar) (G H : ℝ → ℝ) (p : Point) :=
  Jet 4 t r p ∧ ∀ j ≤ 6, iteratedDeriv j H (t p) = iteratedDeriv j G (r p)

lemma matched (ha : Solution s r G p) (hb : Solution s t H p) (h : Agree r t G H p) :
    Matched (compare ha.field hb.field) 4 6 := by
  refine ⟨(jet_iff hb.data.label ha.data.label).mp h.1,?_⟩
  intro j hj
  rw [compare,map_sub,sub_eq_zero]
  change profile j H (t p) = profile j G (r p)
  rw [profile_eq,profile_eq]
  exact h.2 j hj

def Same (s : Spec) (r t : Scalar) (G H : ℝ → ℝ) (p : Point) :=
  t =ᶠ[𝓝 p] r ∧ H =ᶠ[𝓝 (r p)] G ∧
    s.left H t =ᶠ[𝓝 p] s.left G r ∧ s.mode H t =ᶠ[𝓝 p] s.mode G r ∧
    s.right H t =ᶠ[𝓝 p] s.right G r

lemma same (ha : Solution s r G p) (hb : Solution s t H p)
    (he : Fixed ha.field hb.field) : Same s r t G H p := by
  have hr := (eq_iff hb.data.label ha.data.label).mp he.1
  have hm := (eq_iff hb.data.mode ha.data.mode).mp he.2.1
  have hg := (eq_iff (hb.data.profile.comp hb.data.label)
    (ha.data.profile.comp ha.data.label)).mp (he.2.2 0)
  have hn : gradient r p ≠ 0 := fun hz =>
    ha.self_of_nhds.2.1 (by rw [hz,map_zero,LinearMap.zero_apply])
  refine ⟨hr,?_,?_,hm,?_⟩
  · apply (Fiber.Envelope.open_label ha.data.label hn).2 (fun y => H y = G y)
    filter_upwards [hr,hg] with y hy hG
    simpa only [Function.comp_apply,hy] using hG
  · filter_upwards [hr,hm] with y hy he
    simp only [Spec.left,Fiber.Envelope.shear,hy,he]
  filter_upwards [hg,hm] with y hy he
  simp only [Spec.right,Fiber.Envelope.shear,hy,he]

theorem determined (ha : Solution s r G p) (hb : Solution s t H p)
    (ho : ha.field.Test) (h : Agree r t G H p) : Same s r t G H p :=
  same ha hb (field_unique (matched ha hb h) ho)

end Heat.Helmholtz.ScalarJet
