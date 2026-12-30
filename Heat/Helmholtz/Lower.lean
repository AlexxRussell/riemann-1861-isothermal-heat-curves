module

public import Heat.Helmholtz.Arc

@[expose] public section

/-! A normal to the affine span annihilates the first three tangential derivatives.
These lower bounds do not require regularity elsewhere on the component. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b : Scalar} {B : Set Point} {p x : Point}

lemma dot_Z_zero (ho : IsOpen B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) {A : Point → Point}
    (hA : AnalyticOnNhd ℝ A B) {v : Point} {r : ℝ}
    (he : ∀ y ∈ arc a b B p, v ⬝ᵥ A y = r) :
    ∀ x ∈ arc a b B p, v ⬝ᵥ Z a b A x = 0 := by
  intro y hy
  have hm := (on_arc hy).1
  rw [← Z_dot a b (hA _ hm)]
  apply Z_of_arc_constant ho hm (ha _ hm) (hb _ hm)
    (anaDot (A := fun _ => v) analyticAt_const (hA _ hm))
  rw [← arc_eq hy]
  exact fun z hz => (he _ hz).trans (he _ hy).symm

theorem normal_jets (ho : IsOpen B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) {v : Point} {r : ℝ}
    (he : ∀ y ∈ arc a b B p, v ⬝ᵥ gram a b y = r) (hx : x ∈ arc a b B p) :
    v ⬝ᵥ first a b x = 0 ∧ v ⬝ᵥ second a b x = 0 ∧ v ⬝ᵥ third a b x = 0 := by
  have h₁ := dot_Z_zero ho ha hb (A := gram a b) (fun z hz => anaGram (ha z hz) (hb z hz)) he
  have h₂ := dot_Z_zero ho ha hb (A := first a b) (fun z hz => anaFirst (ha z hz) (hb z hz)) h₁
  have h₃ := dot_Z_zero ho ha hb (A := second a b) (fun z hz => anaSecond (ha z hz) (hb z hz)) h₂
  exact ⟨h₁ _ hx,h₂ _ hx,h₃ _ hx⟩

theorem two_of_first (ho : IsOpen B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) (hx : x ∈ arc a b B p)
    (h : first a b x ≠ 0) : 2 ≤ arcRank a b B p := by
  by_contra hn
  have he (y) (hy : y ∈ arc a b B p) : gram a b y = gram a b x := by
    by_contra hne
    exact hn (two_le_rankOn hx hy hne)
  apply h
  exact dotProduct_self_eq_zero.mp
    (normal_jets ho ha hb (v := first a b x)
      (r := first a b x ⬝ᵥ gram a b x) (fun y hy => by rw [he y hy]) hx).1

theorem three_of_wedge (ho : IsOpen B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) (hx : x ∈ arc a b B p)
    (h : wedge a b x ≠ 0) : 3 ≤ arcRank a b B p := by
  apply three_le_of_normals hx (d := first a b x) (e := second a b x) h
  intro v hv
  have he := normal_jets ho ha hb hv hx
  exact ⟨he.1,he.2.1⟩

theorem four_of_volume (ho : IsOpen B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) (hx : x ∈ arc a b B p)
    (h : volume a b x ≠ 0) : arcRank a b B p = 4 := by
  apply (rankOn_four_iff hx).mpr
  intro v hv
  obtain ⟨h₁,h₂,h₃⟩ := normal_jets ho ha hb hv hx
  rw [dotProduct_comm] at h₁ h₂ h₃
  unfold volume wedge at h
  rw [dotProduct_comm] at h
  exact perpendicular_triple h h₁ h₂ h₃

end Heat.Helmholtz
