module

public import Heat.Flows.ChangingReduction
public import Heat.Flows.SnapshotModel

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Changing
open Bivariate
open scoped ContDiff


variable {B U : Set Point} {I : Set ℝ} {f g a : Scalar} {μ k t : ℝ} {u : ℝ → Scalar}
    {p : Point} {q : Labels} {F G : Labels → ℝ}

open Snapshot Quadratic Thermal

def solution (f g : Scalar) (μ r s a b t : ℝ) : Scalar :=
  slice f g r s (exp (μ*t)*a) (exp (μ*t)*b)

lemma solution_eq (f g : Scalar) (μ r s a b t : ℝ) (p : Point) :
    solution f g μ r s a b t p = r+s*f p+exp (μ*t)*(g p*(a*cos (f p)+b*sin (f p))) := by
  rw [solution,slice_eq]
  ring

lemma solution_classical (h : Data B f g μ) (hi : IsOpen I) (r s a b : ℝ) :
    ClassicalOn B I (solution f g μ r s a b) := by
  have hc : CaloricOn B I (solution f g μ r s a b) := by
    intro t _ p hp
    refine ⟨(slice_analytic h r s _ _ p hp).contDiffAt,?_⟩
    have hd : HasDerivAt (fun z => exp (μ*z)) (μ*exp (μ*t)) t := by compute_derivative
    simp_rw [solution_eq]
    apply ((hd.mul_const (g p*(a*cos (f p)+b*sin (f p)))).const_add (r+s*f p)).congr_deriv
    rw [solution,slice_lap h hp,slice_eq]
    ring
  apply hc.classical h.dom hi
  intro t _ x hx
  have hf : ContDiffAt ℝ 1 (fun z : ℝ × Point => f z.2) (t,x) :=
    (h.first x hx).contDiffAt.comp (t,x) contDiffAt_snd
  have hg : ContDiffAt ℝ 1 (fun z : ℝ × Point => g z.2) (t,x) :=
    (h.second x hx).contDiffAt.comp (t,x) contDiffAt_snd
  change ContDiffAt ℝ 1 (fun z : ℝ × Point => solution f g μ r s a b z.1 z.2) (t,x)
  simp_rw [solution_eq]
  exact (contDiffAt_const.add (contDiffAt_const.mul hf)).add
    ((contDiffAt_const.mul contDiffAt_fst).exp.mul
      (hg.mul ((contDiffAt_const.mul hf.cos).add (contDiffAt_const.mul hf.sin))))

lemma agrees_whole {r s a b : ℝ} (h : Agrees B I u (solution f g μ r s a b)) :
    ∀ t ∈ I, basicOnFibres f g B (u t) := by
  intro t ht x hx y hy he
  rw [h t ht hx,h t ht hy,solution,slice,Function.comp_apply,Function.comp_apply,he]

lemma arcs_of_whole (h : ∀ t ∈ I, basicOnFibres f g B (u t)) :
    ∀ t ∈ I, basicOnArcs f g B (u t) := by
  intro t ht x hx y hy z hz
  have hy' := connectedComponentIn_subset _ _ hy
  have hz' := connectedComponentIn_subset _ _ hz
  exact h _ ht _ hy'.1 _ hz'.1 ((pair_eq_iff.mpr hy'.2).trans (pair_eq_iff.mpr hz'.2).symm)

lemma lap_shape {r s a b : ℝ} (h : Data B f g μ) (hp : p ∈ B)
    (he : EqOn (u t) (slice f g r s a b) B) :
    laplacian (u t) p = slice f g 0 0 (μ*a) (μ*b) p := by
  rw [lap_congr (he.eventuallyEq_of_mem (h.dom.mem_nhds hp)),slice_lap h hp,slice_eq,slice_eq]
  ring

theorem time_equation (h : Data B f g μ) (hn : μ ≠ 0) (hc : IsPreconnected B)
    (hi : IsOpen I) (hu : ClassicalOn B I u) (hb : ∀ t ∈ I, basicOnArcs f g B (u t))
    (hp : p ∈ B) (ht : t ∈ I) :
    HasDerivAt (fun s => timeLap u s p) (μ * timeLap u t p) t := by
  obtain ⟨r,s,a,b,he⟩ := snapshot h hn hc ⟨p,hp⟩ hi hu hb ht
  have hz : EqOn (timeLap u t) (slice f g 0 0 (μ*a) (μ*b)) B := fun _ hx => lap_shape h hx he
  apply ((hu.derivative h.dom hi).heat t ht p hp).2.congr_deriv
  rw [lap_congr (hz.eventuallyEq_of_mem (h.dom.mem_nhds hp)),slice_lap h hp,hz hp]


lemma determine {v : ℝ → Scalar} (h : Data B f g μ) (hn : μ ≠ 0) (hc : IsPreconnected B)
    (hi : IsOpen I) (hj : IsPreconnected I) (hu : ClassicalOn B I u) (hv : ClassicalOn B I v)
    (hb : ∀ t ∈ I, basicOnArcs f g B (u t)) (hb' : ∀ t ∈ I, basicOnArcs f g B (v t))
    (ht : t ∈ I) (he : EqOn (u t) (v t) B) :
    Agrees B I u v := by
  intro r hr p hp
  have hu' (s) (hs : s ∈ I) := time_equation h hn hc hi hu hb hp hs
  have hv' (s) (hs : s ∈ I) := time_equation h hn hc hi hv hb' hp hs
  have hd (s) (hs : s ∈ I) : HasDerivAt (fun z => timeLap u z p - timeLap v z p)
      (μ * (timeLap u s p - timeLap v s p)) s :=
    ((hu' s hs).fun_sub (hv' s hs)).congr_deriv (by ring)
  obtain ⟨c,hec⟩ := exponential_ode hi hj ht hd
  have he₀ : timeLap u t p = timeLap v t p :=
    lap_congr (he.eventuallyEq_of_mem (h.dom.mem_nhds hp))
  have hzero : c = 0 := (mul_eq_zero.mp ((hec t ht).symm.trans (sub_eq_zero.mpr he₀))).resolve_right
    (exp_ne_zero _)
  have hconst (s) (hs : s ∈ I) : HasDerivAt (fun z => u z p - v z p) 0 s :=
    ((hu.heat s hs p hp).2.fun_sub (hv.heat s hs p hp).2).congr_deriv
      ((hec s hs).trans (by rw [hzero,zero_mul]))
  exact sub_eq_zero.mp ((constant_on_interval hi hj hconst r hr t ht).trans (sub_eq_zero.mpr (he hp)))

theorem dynamics (h : Data B f g μ) (hn : μ ≠ 0) (hc : IsPreconnected B)
    (hne : B.Nonempty) (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hu : ClassicalOn B I u) (hb : ∀ t ∈ I, basicOnArcs f g B (u t)) :
    ∃ r s a b, Agrees B I u (solution f g μ r s a b) := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨r,s,a,b,he⟩ := snapshot h hn hc hne hi hu hb ht
  refine ⟨r,s,a/exp (μ*t),b/exp (μ*t),determine h hn hc hi hj hu (solution_classical h hi _ _ _ _)
    hb (arcs_of_whole (agrees_whole (fun _ _ _ _ => rfl))) ht ?_⟩
  rw [solution,mul_div_cancel₀ _ (exp_ne_zero _),mul_div_cancel₀ _ (exp_ne_zero _)]
  exact he

theorem agrees_unique (h : Data B f g μ) (hne : B.Nonempty) (ht : I.Nonempty)
    {r s a b R L A D : ℝ}
    (e : Agrees B I u (solution f g μ r s a b)) (e' : Agrees B I u (solution f g μ R L A D)) :
    r = R ∧ s = L ∧ a = A ∧ b = D := by
  obtain ⟨p,hp⟩ := hne
  obtain ⟨t,ht⟩ := ht
  have he : solution f g μ r s a b t =ᶠ[𝓝 p] solution f g μ R L A D t :=
    ((e t ht).symm.trans (e' t ht)).eventuallyEq_of_mem (h.dom.mem_nhds hp)
  have he' := recover_identity
    (P := fun q => form r s (exp (μ*t)*a) (exp (μ*t)*b) q =
      form R L (exp (μ*t)*A) (exp (μ*t)*D) q) (h.first _ hp) (h.second _ hp) (h.reg _ hp) he
  obtain ⟨hr,hs,ha,hb⟩ := form_unique (p := pair f g p) he'
  exact ⟨hr,hs,mul_left_cancel₀ (exp_ne_zero _) ha,mul_left_cancel₀ (exp_ne_zero _) hb⟩


abbrev Params := Fin 4 → ℝ

def realize (f g : Scalar) (μ : ℝ) (v : Params) := solution f g μ (v 0) (v 1) (v 2) (v 3)

lemma unique (h : Data B f g μ) (hne : B.Nonempty) (ht : I.Nonempty) {v w : Params}
    (hv : Agrees B I u (realize f g μ v)) (hw : Agrees B I u (realize f g μ w)) : v = w := by
  obtain ⟨hr,hs,ha,hb⟩ := agrees_unique h hne ht hv hw
  ext i
  fin_cases i
  · exact hr
  · exact hs
  · exact ha
  · exact hb

theorem classification (h : Data B f g μ) (hn : μ ≠ 0) (hc : IsPreconnected B)
    (hne : B.Nonempty) (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty) :
    ClassicalOn B I u ∧ (∀ t ∈ I, basicOnArcs f g B (u t)) ↔
      ∃! v : Params, Agrees B I u (realize f g μ v) := by
  constructor
  · rintro ⟨hu,hb⟩
    obtain ⟨r,s,a,b,he⟩ := dynamics h hn hc hne hi hj ht hu hb
    have hz : Agrees B I u (realize f g μ ![r,s,a,b]) := he
    exact ⟨_,hz,fun _ hv => unique h hne ht hv hz⟩
  rintro ⟨v,hv,_⟩
  exact ⟨hv.classical h.dom hi (solution_classical h hi _ _ _ _),arcs_of_whole (agrees_whole hv)⟩

theorem whole_classification (h : Data B f g μ) (hn : μ ≠ 0) (hc : IsPreconnected B)
    (hne : B.Nonempty) (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty) :
    ClassicalOn B I u ∧ (∀ t ∈ I, basicOnFibres f g B (u t)) ↔
      ∃! v : Params, Agrees B I u (realize f g μ v) := by
  constructor
  · rintro ⟨hu,hb⟩
    exact (classification h hn hc hne hi hj ht).mp ⟨hu,arcs_of_whole hb⟩
  rintro ⟨v,hv,_⟩
  exact ⟨hv.classical h.dom hi (solution_classical h hi _ _ _ _),agrees_whole hv⟩

end Changing
end Heat.Flows
