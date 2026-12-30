module

public import Heat.Flows.Chart
public import Heat.Flows.Plane

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! From a unique local representation to one formula on a connected domain. -/

theorem convex_physical_ball (p : Point) (r : ℝ) : Convex ℝ (ball p r) := by
  intro x hx y hy a b ha hb he
  refine ⟨hx.1,?_⟩
  have hi (i : Fin 3) : ((a • x + b • y) i - p i)^2 ≤
      a * (x i - p i)^2 + b * (y i - p i)^2 := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have ht : b = 1-a := by linarith
    have h := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))
    rw [ht] at *
    linarith only [h]
  have hu : a*((x 0 - p 0)^2 + (x 1 - p 1)^2 + (x 2 - p 2)^2) +
      b*((y 0 - p 0)^2 + (y 1 - p 1)^2 + (y 2 - p 2)^2) < r^2 := by
    have hr : a*r^2+b*r^2 = r^2 := by rw [← add_mul,he,one_mul]
    rcases ha.eq_or_lt with h|h
    · rw [← h] at he ⊢
      rw [zero_mul,zero_add,show b = 1 by linarith,one_mul]
      exact hy.2
    · exact lt_of_lt_of_eq (add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left hx.2 h) (mul_le_mul_of_nonneg_left hy.2.le hb)) hr
  simp only [Set.mem_ofPred_eq]
  linarith only [hi 0,hi 1,hi 2,hu]

theorem preconnected_ball (p : Point) (r : ℝ) : IsPreconnected (ball p r) :=
  (convex_physical_ball p r).isPreconnected

variable {B : Set Point} {p : Point} {u a b : Scalar}

theorem glue {V : Type*} {g : V → Scalar} (hc : IsPreconnected B) (hp : p ∈ B)
    (hl : ∀ x ∈ B, ∃ c, u =ᶠ[𝓝 x] g c)
    (hu : ∀ x ∈ B, ∀ c d, g c =ᶠ[𝓝 x] g d → c = d) :
    ∃ c, ∀ x ∈ B, u =ᶠ[𝓝 x] g c := by
  obtain ⟨c,hc'⟩ := hl p hp
  refine ⟨c,fun x hx => ?_⟩
  let P (x : Point) := u =ᶠ[𝓝 x] g c
  have h (x) (hx : x ∈ B) : ∀ᶠ y in 𝓝[B] x, P x ↔ P y := by
    obtain ⟨d,hd⟩ := hl x hx
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (eventually_eventually_nhds.mpr hd)] with y hy he
    constructor
    · intro h'
      have := hu x hx c d (h'.symm.trans hd)
      unfold P
      exact this.symm ▸ (show u =ᶠ[𝓝 y] g d from he)
    · intro h'
      have := hu y hy c d (h'.symm.trans (show u =ᶠ[𝓝 y] g d from he))
      unfold P
      exact this.symm ▸ hd
  exact (hc.induction₂ (fun x y => P x ↔ P y) h (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hp hx).mp hc'

/-- The classical heat equation on the open space-time domain. -/
def CaloricOn (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) : Prop :=
  ∀ t ∈ I, ∀ x ∈ B, ContDiffAt ℝ 2 (u t) x ∧
    HasDerivAt (fun s => u s x) (laplacian (u t) x) t

theorem Caloric.onSet {u : ℝ → Scalar} (h : Caloric u) (B : Set Point) (I : Set ℝ) :
    CaloricOn B I u := fun t _ x _ => ⟨(h.1 t).contDiffAt,h.2 t x⟩

theorem lap_basic {I : Set ℝ} {u : ℝ → Scalar} {t : ℝ} (ho : IsOpen I)
    (hu : CaloricOn B I u) (hf : ∀ t ∈ I, basicOnArcs a b B (u t)) (ht : t ∈ I) :
    basicOnArcs a b B (laplacian (u t)) := by
  intro p hp x hx y hy
  have hx' := (connectedComponentIn_subset _ _ hx).1
  have hy' := (connectedComponentIn_subset _ _ hy).1
  have he : (fun s => u s x) =ᶠ[𝓝 t] fun s => u s y := by
    filter_upwards [ho.mem_nhds ht] with s hs
    exact hf s hs p hp x hx y hy
  exact (hu t ht x hx').2.unique ((hu t ht y hy').2.congr_of_eventuallyEq he)


lemma neighborhood_ball {P : Point → Prop} (h : ∀ᶠ x in 𝓝 p, P x) :
    ∃ U : Set Point, IsOpen U ∧ IsPreconnected U ∧ p ∈ U ∧ ∀ x ∈ U, P x := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨Metric.ball p r,Metric.isOpen_ball,(convex_ball p r).isPreconnected,
    Metric.mem_ball_self hr,fun _ hx => hsub hx⟩

lemma local_affine {F : Labels → ℝ}
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hf : ContDiffAt ℝ 2 F (pair a b p)) (he : u =ᶠ[𝓝 p] F ∘ pair a b)
    (hz : ∀ᶠ x in 𝓝 p, Hess F (pair a b x) = 0) :
    ∃ r s c : ℝ, ∀ᶠ x in 𝓝 p, u x = r * a x + s * b x + c := by
  have hd := (pair_continuous ha.continuousAt hb.continuousAt).eventually
    (hf.eventually (by decide))
  obtain ⟨U,ho,hc,hp,hU⟩ := neighborhood_ball ((ha.eventually (by decide)).and
    ((hb.eventually (by decide)).and (hd.and hz)))
  obtain ⟨L,c,hL⟩ := affine_of_dense (D := U) (F := F) (a := a) (b := b) ho hc
    (fun x hx => (hU _ hx).1.differentiableAt (by decide))
    (fun x hx => (hU _ hx).2.1.differentiableAt (by decide))
    (fun x hx => (hU _ hx).2.2.1) (Set.Subset.refl U) subset_closure
    (fun x hx => (hU _ hx).2.2.2)
  refine ⟨L e₁,L e₂,c,?_⟩
  filter_upwards [ho.mem_nhds hp,he] with x hx he'
  rw [he',Function.comp_apply,hL x hx,pair,linear_eval]
  ring

theorem glue_affine (hc : IsPreconnected B) (hp : p ∈ B)
    (ha : ∀ x ∈ B, DifferentiableAt ℝ a x) (hb : ∀ x ∈ B, DifferentiableAt ℝ b x)
    (hr : ∀ x ∈ B, regular a b x)
    (hf : ∀ x ∈ B, ∃ r s c : ℝ, ∀ᶠ y in 𝓝 x, u y = r * a y + s * b y + c) :
    ∃ r s c : ℝ, ∀ x ∈ B, u x = r * a x + s * b x + c := by
  let g : ℝ × ℝ × ℝ → Scalar := fun i x => i.1 * a x + i.2.1 * b x + i.2.2
  have hl (x) (hx : x ∈ B) : ∃ c, u =ᶠ[𝓝 x] g c := by
    obtain ⟨r,s,c,he⟩ := hf _ hx
    exact ⟨(r,s,c),he⟩
  have hu (x) (hx : x ∈ B) : ∀ c d, g c =ᶠ[𝓝 x] g d → c = d := by
    rintro ⟨r,s,c⟩ ⟨u,v,d⟩ h
    have he : ∀ᶠ y in 𝓝 x, (r-u) * a y + (s-v) * b y + (c-d) = 0 := by
      filter_upwards [h] with y hy
      change r * a y + s * b y + c = u * a y + v * b y + d at hy
      linear_combination hy
    obtain ⟨hr',hs,hc'⟩ := affine_independent (ha _ hx) (hb _ hx) (hr _ hx) he
    rw [sub_eq_zero.mp hr',sub_eq_zero.mp hs,sub_eq_zero.mp hc']
  obtain ⟨⟨r,s,c⟩,h⟩ := glue hc hp hl hu
  exact ⟨r,s,c,fun x hx => (h _ hx).self_of_nhds⟩


end Heat.Flows
