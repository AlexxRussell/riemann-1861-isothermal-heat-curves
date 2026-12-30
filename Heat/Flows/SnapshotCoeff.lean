module

public import Heat.Flows.SnapshotAffine
public import Heat.Flows.Descent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

/-- One affine spatial profile. The last coordinate is the intercept. -/
def eval (a b : Scalar) (w : Point) (x : Point) := w 0 * a x + w 1 * b x + w 2

variable {w v d : Point} {W : ℝ → Point} {t : ℝ}

lemma eval_injective (h : Chart B a b) (hn : B.Nonempty)
    (he : EqOn (eval a b w) (eval a b v) B) : w = v := by
  obtain ⟨y,hy⟩ := hn
  have hh : ∀ᶠ x in 𝓝 y, (w 0 - v 0)*a x + (w 1 - v 1)*b x + (w 2 - v 2) = 0 := by
    filter_upwards [h.dom.mem_nhds hy] with x hx
    have hh := he hx
    unfold eval at hh
    linear_combination hh
  obtain ⟨h₁,h₂,h₃⟩ := affine_independent ((h.left _ hy).differentiableAt (by decide))
    ((h.right _ hy).differentiableAt (by decide)) (h.reg _ hy) hh
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h₁
  · exact sub_eq_zero.mp h₂
  · exact sub_eq_zero.mp h₃

lemma eval_gradient (h : Chart B a b) (hx : x ∈ B) (w : Point) :
    gradient (eval a b w) x = w 0 • gradient a x + w 1 • gradient b x :=
  grad_affine ((h.left _ hx).differentiableAt (by decide))
    ((h.right _ hx).differentiableAt (by decide)) _ _ _

lemma eval_deriv (h : HasDerivAt W d t) (a b : Scalar) (x : Point) :
    HasDerivAt (fun r => eval a b (W r) x) (eval a b d x) t := by
  rw [hasDerivAt_pi] at h
  exact (((h 0).mul_const (a x)).fun_add ((h 1).mul_const (b x))).fun_add (h 2)

lemma inside_open {D : Set ℝ} {r : ℝ} (ho : IsOpen D) (hr : r ∈ D) :
    ∃ s ∈ D, r < s := by
  obtain ⟨l,u,hlu,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hr)
  obtain ⟨z,hz,hz'⟩ := exists_between hlu.2
  exact ⟨z,hh ⟨hlu.1.trans hz,hz'⟩,hz⟩

lemma Chart.samples (h : Chart B a b) (hp : p ∈ B) :
    ∃ x ∈ B, ∃ y ∈ B, a x ≠ a p ∧ b x = b p ∧ a y = a p ∧ b y ≠ b p := by
  have ho := labels_open h.dom h.left h.right h.reg
  obtain ⟨D,E,hd,_,h₀,he,_,h₁,hh⟩ := label_rectangle
    (P := fun z => z ∈ pair a b '' B) (ho.eventually_mem (mem_image_of_mem _ hp))
  obtain ⟨r,hr,hp'⟩ := inside_open hd h₀
  obtain ⟨s,hs,hq'⟩ := inside_open he h₁
  obtain ⟨x,hx,hx'⟩ := hh r hr _ h₁
  obtain ⟨y,hy,hy'⟩ := hh _ h₀ s hs
  refine ⟨x,hx,y,hy,?_,congrFun hx' 1,congrFun hy' 0,?_⟩
  · exact ne_of_eq_of_ne (congrFun hx' 0) hp'.ne'
  · exact ne_of_eq_of_ne (congrFun hy' 1) hq'.ne'

/-- Recover differentiable time coefficients by evaluating at three
fixed spatial points. No differentiation in space and time is interchanged. -/
theorem coefficient_deriv (h : Chart B a b) (hn : B.Nonempty) (hi : IsOpen I)
    (hu : CaloricOn B I u) (he : ∀ s ∈ I, EqOn (u s) (eval a b (W s)) B)
    (ht : t ∈ I) : ∃ d, HasDerivAt W d t ∧ EqOn (laplacian (u t)) (eval a b d) B := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨x,hx,y,hy,ha,hb,hc,hd⟩ := h.samples hp
  have h₁ := (((hu t ht _ hx).2.fun_sub (hu t ht _ hp).2).div_const (a x - a p))
  have h₂ := (((hu t ht _ hy).2.fun_sub (hu t ht _ hp).2).div_const (b y - b p))
  let r := (laplacian (u t) x - laplacian (u t) p) / (a x - a p)
  let v := (laplacian (u t) y - laplacian (u t) p) / (b y - b p)
  have hw : HasDerivAt (fun s => W s 0) r t := by
    apply h₁.congr_of_eventuallyEq
    filter_upwards [hi.mem_nhds ht] with s hs
    rw [he s hs hx,he s hs hp,eval,eval,hb,eq_div_iff (sub_ne_zero.mpr ha)]
    ring
  have hv : HasDerivAt (fun s => W s 1) v t := by
    apply h₂.congr_of_eventuallyEq
    filter_upwards [hi.mem_nhds ht] with s hs
    rw [he s hs hy,he s hs hp,eval,eval,hc,eq_div_iff (sub_ne_zero.mpr hd)]
    ring
  let d := ![r,v,laplacian (u t) p - r * a p - v * b p]
  have hh : HasDerivAt W d t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hw
    · exact hv
    apply (((hu _ ht _ hp).2.fun_sub (hw.mul_const (a p))).fun_sub
      (hv.mul_const (b p))).congr_of_eventuallyEq
    filter_upwards [hi.mem_nhds ht] with s hs
    rw [he s hs hp,eval]
    simp only [Fin.reduceFinMk]
    ring
  refine ⟨d,hh,fun z hz => (hu _ ht _ hz).2.unique ((eval_deriv hh a b z).congr_of_eventuallyEq ?_)⟩
  filter_upwards [hi.mem_nhds ht] with s hs
  exact he s hs hz


theorem affine_coordinates (h : Chart B a b) (hn : B.Nonempty) (hi : IsOpen I)
    (hu : CaloricOn B I u) (he : ∀ t ∈ I, AffineSpace B a b (u t)) :
    ∃ W : ℝ → Point, (∀ t ∈ I, EqOn (u t) (eval a b (W t)) B) ∧
      ∀ t ∈ I, HasDerivAt W (deriv W t) t ∧
        EqOn (laplacian (u t)) (eval a b (deriv W t)) B := by
  have hh (s) (hs : s ∈ I) : ∃ w, EqOn (u s) (eval a b w) B := by
    obtain ⟨r,v,d,hw⟩ := he s hs
    exact ⟨![r,v,d],fun _ hx => hw _ hx⟩
  choose! W hW using hh
  refine ⟨W,hW,?_⟩
  intro s hs
  obtain ⟨v,hv,he'⟩ := coefficient_deriv h hn hi hu hW hs
  rw [hv.deriv]
  exact ⟨hv,he'⟩

/-- The two rows of the affine Laplacian in snapshot coordinates. -/
structure Closed (B : Set Point) (a b : Scalar) (P Q : Point) : Prop where
  left : EqOn (laplacian a) (eval a b P) B
  right : EqOn (laplacian b) (eval a b Q) B

theorem System.closed (h : System B I a b u) (hmax : Maximal B a b)
    {s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (ha : Active B (u t) (u s)) :
    Chart B (u t) (u s) ∧ ∃ P Q, Closed B (u t) (u s) P Q := by
  obtain ⟨hr,_,he⟩ := h.rigidity hmax ht hs ha
  have hq : Chart B (u t) (u s) :=
    ⟨h.dom,h.smooth ht,h.smooth hs,fun _ hx => (hr _ hx).1⟩
  obtain ⟨y,hy,_⟩ := ha
  obtain ⟨W,_,hw⟩ := affine_coordinates hq ⟨y,hy⟩ h.time h.heat.heat he
  exact ⟨hq,deriv W t,deriv W s,(hw t ht).2,(hw s hs).2⟩

end Snapshot
end Heat.Flows
