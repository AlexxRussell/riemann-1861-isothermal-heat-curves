module

public import Heat.Helmholtz.NullSeed

@[expose] public section

/-! Removing the two vertical exponentials gives a horizontal Cauchy-Riemann pair. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c : Scalar} {B : Set Point} {μ ν ρ α β γ : ℝ}

def weight (α : ℝ) (x : Point) := exp (-α*x 2)
def strip (α : ℝ) (a : Scalar) (x : Point) := weight α x * a x

lemma weight_analytic (α : ℝ) (x : Point) : AnalyticAt ℝ (weight α) x := by
  have hz : AnalyticAt ℝ (fun x : Point => x 2) x :=
    (ContinuousLinearMap.proj 2 : Point →L[ℝ] ℝ).analyticAt _
  exact (analyticAt_const.mul hz).rexp'

lemma strip_analytic (α : ℝ) (h : AnalyticAt ℝ a o) : AnalyticAt ℝ (strip α a) o :=
  (weight_analytic α o).mul h

lemma weight_dir (α : ℝ) (u x : Point) :
    D u (weight α) x = -(α*weight α x)*u 2 := by
  apply (D_line u (weight_analytic α x)).unique
  unfold weight
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  compute_derivative

lemma weight_eq (α : ℝ) (o : Point) :
    Vertical (germ (weight_analytic α o)) ∧
    Z (germ (weight_analytic α o)) = -(C o α * germ (weight_analytic α o)) := by
  unfold Vertical X Y Z
  constructor
  · constructor <;> rw [dir_germ,germ_zero] <;> filter_upwards with z <;> simp [weight_dir,axis]
  rw [dir_germ,germ_scale,eq_neg_iff_add_eq_zero,germ_add,germ_zero]
  filter_upwards with z
  simp [weight_dir,axis]

lemma weight_ne (α : ℝ) (o : Point) : germ (weight_analytic α o) ≠ 0 :=
  germ_ne _ (exp_ne_zero _)

def dx (a : Scalar) := D (axis 0) a
def dy (a : Scalar) := D (axis 1) a
def dz (a : Scalar) := D (axis 2) a

structure Horizontal (B : Set Point) (f g : Scalar) (d : ℝ) : Prop where
  nonzero : d ≠ 0
  left : ∀ x ∈ B, dz f x = 0
  right : ∀ x ∈ B, dz g x = 0
  first : ∀ x ∈ B, dx g x + d * dy f x = 0
  second : ∀ x ∈ B, dy g x = d * dx f x

structure Separated (B : Set Point) (a b c : Scalar) (α β d γ : ℝ) : Prop where
  nonzero : γ ≠ 0
  product : ∀ x ∈ B, c x = γ*a x*b x
  horizontal : Horizontal B (strip α a) (strip β b) d

lemma global_zero {f : Scalar} (hc : IsPreconnected B) (hx : o ∈ B)
    (hf : AnalyticOnNhd ℝ f B) (he : germ (hf o hx) = 0) :
    ∀ x ∈ B, f x = 0 := by
  have he' : f =ᶠ[𝓝 o] fun _ => 0 := (germ_zero _).mp he
  exact fun _ hy => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx he' hy

lemma global_eq {f g : Scalar} (hc : IsPreconnected B) (hx : o ∈ B)
    (hf : AnalyticOnNhd ℝ f B) (hg : AnalyticOnNhd ℝ g B) (he : germ (hf o hx) = germ (hg o hx)) :
    ∀ x ∈ B, f x = g x :=
  fun _ hy => hf.eqOn_of_preconnected_of_eventuallyEq hg hc hx ((germ_eq _ _).mp he) hy

theorem Product.separate {Q : Frac o} (hc : IsPreconnected B) (hx : o ∈ B)
    (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B) (hd : AnalyticOnNhd ℝ c B)
    (h : Product (germ (ha _ hx)) (germ (hb _ hx)) (germ (hd _ hx)) Q α β γ) :
    ∃ d : ℝ, Separated B a b c α β d γ := by
  obtain ⟨hf,he⟩ := weight_eq α o
  obtain ⟨hg,hi⟩ := weight_eq β o
  obtain ⟨d,hne,h₁,h₂,h₃,h₄⟩ := h.normalize (weight_ne α o) (weight_ne β o) hf hg he hi
  have hu : AnalyticOnNhd ℝ (strip α a) B := fun _ hy => strip_analytic α (ha _ hy)
  have hv : AnalyticOnNhd ℝ (strip β b) B := fun _ hy => strip_analytic β (hb _ hy)
  have h₀ : germ (weight_analytic α o)*germ (ha _ hx) = germ (hu _ hx) := germ_mul _ _
  have h₅ : germ (weight_analytic β o)*germ (hb _ hx) = germ (hv _ hx) := germ_mul _ _
  rw [h₀] at h₁
  rw [h₅] at h₂
  rw [h₀,h₅,eq_neg_iff_add_eq_zero] at h₃
  rw [h₀,h₅] at h₄
  unfold Z at h₁ h₂
  unfold X Y at h₃ h₄
  simp only [dir_germ,germ_scale,germ_add] at h₁ h₂ h₃ h₄
  have hh := h.cross
  rw [germ_scale,germ_mul] at hh
  refine ⟨d,h.factor,?_,hne,?_,?_,?_,?_⟩
  · exact global_eq hc hx hd (g := fun y => γ*a y*b y)
      (fun _ hy => (analyticAt_const.mul (ha _ hy)).mul (hb _ hy)) hh
  · exact global_zero hc hx (f := dz (strip α a)) (fun _ hy => anaD (hu _ hy) _) h₁
  · exact global_zero hc hx (f := dz (strip β b)) (fun _ hy => anaD (hv _ hy) _) h₂
  · exact global_zero hc hx (f := fun y => dx (strip β b) y + d*dy (strip α a) y)
      (fun _ hy => (anaD (hv _ hy) _).add (analyticAt_const.mul (anaD (hu _ hy) _))) h₃
  exact global_eq hc hx (f := dy (strip β b)) (g := fun y => d*dx (strip α a) y)
    (fun _ hy => anaD (hv _ hy) _) (fun _ hy => analyticAt_const.mul (anaD (hu _ hy) _)) h₄

end Heat.Helmholtz.Null
