module

public import Heat.Flows.PolarSign

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Polar
open Heat.Weighted
open scoped ContDiff

variable {B : Set Point} {p c : Point} {θ : Scalar} {k ρ : ℝ}

open Changing Snapshot Quadratic

variable {I : Set ℝ} {u : ℝ → Scalar}

def witness (c : Point) (k : ℝ) := solution (angle c) (height k) (k^2) 0 1 (c 0) (c 1)

theorem spanning_system (hr : 0 < ρ) (hc : ρ ≤ r c) (hk : 0 < k)
    (hi : IsOpen I) (ht : I.Nonempty) :
    System (ball c ρ) I (angle c) (height k) (witness c k) ∧
    ∀ t ∈ I, basicOnFibres (angle c) (height k) (ball c ρ) (witness c k t) := by
  have h := branch hr hc
  have H := h.chart hk
  have hb : ∀ t ∈ I, basicOnFibres (angle c) (height k) (ball c ρ) (witness c k t) :=
    agrees_whole (fun _ _ _ _ => rfl)
  refine ⟨⟨H.toChart,preconnected_ball _ _,hi,solution_classical H hi _ _ _ _,
    arcs_of_whole hb,?_⟩,hb⟩
  intro p hp
  exact (spans_iff H (sq_pos_of_pos hk).ne' hi ht hp _ _ _ _).mpr
    ⟨one_ne_zero,(h.positive (c := c) (fun _ => linear_bound hc) hp).ne'⟩

/-- Every classical solution on any ball avoiding the polar axis has
one and only one set of four coefficients. The time interval need not contain 0. -/
theorem classification (hr : 0 < ρ) (hc : ρ ≤ r c) (hk : 0 < k)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty) :
    (ClassicalOn (ball c ρ) I u ∧
       (∀ t ∈ I, basicOnArcs (angle c) (height k) (ball c ρ) (u t)) ↔
      ∃! v : Params, Agrees (ball c ρ) I u (Changing.realize (angle c) (height k) (k^2) v)) ∧
    (ClassicalOn (ball c ρ) I u ∧
       (∀ t ∈ I, basicOnFibres (angle c) (height k) (ball c ρ) (u t)) ↔
      ∃! v : Params, Agrees (ball c ρ) I u (Changing.realize (angle c) (height k) (k^2) v)) := by
  have h := (branch hr hc).chart hk
  have hn := (sq_pos_of_pos hk).ne'
  have hb : (ball c ρ).Nonempty := ⟨c,mem_ball hr⟩
  exact ⟨Changing.classification h hn (preconnected_ball _ _) hb hi hj ht,
    whole_classification h hn (preconnected_ball _ _) hb hi hj ht⟩

theorem dimension (hr : 0 < ρ) (hc : ρ ≤ r c) (hk : 0 < k)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty) :
    Dimension (ball c ρ) I (fun u => ClassicalOn (ball c ρ) I u ∧
      (∀ t ∈ I, basicOnArcs (angle c) (height k) (ball c ρ) (u t))) 4 ∧
    Dimension (ball c ρ) I (fun u => ClassicalOn (ball c ρ) I u ∧
      (∀ t ∈ I, basicOnFibres (angle c) (height k) (ball c ρ) (u t))) 4 :=
  Changing.dimension ((branch hr hc).chart hk) (sq_pos_of_pos hk).ne'
    (preconnected_ball _ _) ⟨_,mem_ball hr⟩ hi hj ht


namespace Branch
variable (h : Branch B θ) (hk : 0 < k) (hp : p ∈ B)

include h hk hp

theorem jet_zero :
    jetDisc θ (height k) p = 0 ↔ p 2 = 0 ∨ height k p = 1 := by
  have hr := h.away _ hp
  have hs : sinh (k*p 2) = 0 ↔ p 2 = 0 := by
    rw [← sinh_zero,Real.sinh_inj]
    simp [hk.ne']
  have hd : (height k p)^2 - 1 = 0 ↔ height k p = 1 := by
    rw [sub_eq_zero,← one_pow 2,sq_eq_sq₀ (height_pos hk hr).le (by norm_num : (0:ℝ) ≤ 1),one_pow]
  rw [h.jet hk hp,mul_eq_zero,hd]
  simp [div_eq_zero_iff,hr.ne',hs]

omit hp in
lemma cross {U : Set Point} (ho : IsOpen U) (hs : U ⊆ B) (hm : p ∈ U) :
    ∃ x ∈ U, ∃ y ∈ U, height k x < height k p ∧ height k p < height k y := by
  have H := ((h.chart hk).toChart).restrict ho hs
  have hh := labels_open ho H.left H.right H.reg
  obtain ⟨D,E,_,_,h₀,he,_,h₁,hh'⟩ := label_rectangle
    (P := fun z => z ∈ pair θ (height k) '' U) (hh.eventually_mem (mem_image_of_mem _ hm))
  obtain ⟨l,u,hlu,hw⟩ := mem_nhds_iff_exists_Ioo_subset.mp (he.mem_nhds h₁)
  obtain ⟨s,hs₁,hs₂⟩ := exists_between hlu.1
  obtain ⟨t,ht₁,ht₂⟩ := exists_between hlu.2
  obtain ⟨x,hx,hx'⟩ := hh' _ h₀ s (hw ⟨hs₁,hs₂.trans hlu.2⟩)
  obtain ⟨y,hy,hy'⟩ := hh' _ h₀ t (hw ⟨hlu.1.trans ht₁,ht₂⟩)
  exact ⟨x,hx,y,hy,lt_of_eq_of_lt (congrFun hx' 1) hs₂,lt_of_lt_of_eq ht₁ (congrFun hy' 1).symm⟩

end Branch


/-- The polar example changes type exactly on balls that meet h = 1.
This criterion uses intrinsic regions and does not require Z to be nonzero. -/
theorem changing_iff (hr : 0 < ρ) (hc : ρ ≤ r c) (hk : 0 < k) :
    Regime.IIIb.holds (angle c) (height k) (ball c ρ) ↔
      ∃ p ∈ ball c ρ, height k p = 1 := by
  have h := branch hr hc
  have H := (spanning_system hr hc hk isOpen_univ univ_nonempty).1
  have hs (ε : ℝ) : (side (angle c) (height k) (ball c ρ) ε).Nonempty ↔
      ∃ p ∈ ball c ρ, 0 < ε * (height k p ^ 2 - 1) := by
    rw [← H.region_nonempty (fun _ hx => (h.ranks hk hx).1)]
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,hp.1,(h.sign_region hk hp.1 ε).mp hp⟩
    rintro ⟨p,hp,hε⟩
    exact ⟨p,(h.sign_region hk hp ε).mpr hε⟩
  rw [Regime.holds]
  constructor
  · rintro ⟨hp,hm,_⟩
    obtain ⟨x,hx,hx'⟩ := (hs 1).mp hp
    obtain ⟨y,hy,hy'⟩ := (hs (-1)).mp hm
    have hp' : 1 ≤ height k x := by
      nlinarith [height_pos hk (h.away x hx)]
    have hm' : height k y ≤ 1 := by nlinarith
    exact H.conn.intermediate_value hy hx ((h.chart hk).second.continuousOn)
      (show (1:ℝ) ∈ Icc (height k y) (height k x) from ⟨hm',hp'⟩)
  rintro ⟨p,hp,he⟩
  obtain ⟨x,hx,y,hy,hx',hy'⟩ := h.cross hk h.dom Subset.rfl hp
  rw [he] at hx' hy'
  have hp' := (hs 1).mpr ⟨y,hy,by nlinarith⟩
  have hm' := (hs (-1)).mpr ⟨x,hx,by nlinarith [height_pos hk (h.away _ hx)]⟩
  exact ⟨hp',hm',H.dense_sides (hp'.mono subset_union_left),p,hp,
    (h.jet_zero hk hp).mpr (Or.inr he)⟩

def center : Point := ![cosh 1,0,1]

lemma center_radius : r center = cosh 1 := by
  have hh : 0 ≤ cosh 1 := (cosh_pos _).le
  simp [r,center,sqrt_sq hh]

theorem example_ball :
    Regime.IIIb.holds (angle center) (height 1) (ball center (1/2)) ∧
      ∀ x ∈ ball center (1/2),
        (jetDisc (angle center) (height 1) x = 0 ↔ height 1 x = 1) := by
  have hc : 1/2 ≤ r center := by rw [center_radius]; linarith [one_le_cosh 1]
  have hr : (0:ℝ) < 1/2 := by norm_num
  refine ⟨(changing_iff hr hc one_pos).mpr ⟨_,mem_ball hr,?_⟩,?_⟩
  · rw [height,center_radius]
    simpa [center] using div_self (cosh_pos 1).ne'
  intro x hx
  have hz : x 2 ≠ 0 := by
    intro hh
    have ht := hx.2
    simp [center,hh] at ht
    nlinarith [sq_nonneg (x 0 - cosh 1),sq_nonneg (x 1)]
  rw [(branch hr hc).jet_zero one_pos hx,or_iff_right hz]

end Polar
end Heat.Flows
