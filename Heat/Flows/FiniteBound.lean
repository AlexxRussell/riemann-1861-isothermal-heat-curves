module

public import Heat.Flows.FiniteFlow
public import Heat.Flows.SnapshotFour

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace FiniteHeat
open Snapshot Heat.Helmholtz Quadratic Thermal
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b f g : Scalar} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t : ℝ} {n : ℕ}

variable {ho : IsOpen B} {p : Point} {t s : ℝ} {w : Scalar}

def affine (B : Set Point) (f g : Scalar) : Point →ₗ[ℝ] (B → ℝ) where
  toFun v := view B (Snapshot.eval f g v)
  map_add' v w := by
    funext x
    simp only [view,LinearMap.coe_mk,AddHom.coe_mk,Snapshot.eval,Pi.add_apply]
    ring
  map_smul' c v := by
    funext x
    simp only [view,LinearMap.coe_mk,AddHom.coe_mk,Snapshot.eval,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply]
    ring

lemma affine_injective (hf : AnalyticOnNhd ℝ f B) (hg : AnalyticOnNhd ℝ g B)
    (ho : IsOpen B) (hp : p ∈ B) (hr : regular f g p) :
    Function.Injective (affine B f g) := by
  intro v w hv
  obtain ⟨U,hu,_,hm,hU⟩ := neighborhood_ball ((ho.eventually_mem hp).and
    ((anaTangent (hf _ hp) (hg _ hp)).continuousAt.eventually_ne
      (show Heat.Helmholtz.tangent f g p ≠ 0 from hr)))
  have h : Chart U f g :=
    ⟨hu,fun _ hx => (hf _ (hU _ hx).1).contDiffAt,fun _ hx => (hg _ (hU _ hx).1).contDiffAt,
     fun _ hx => (hU _ hx).2⟩
  exact eval_injective h ⟨p,hm⟩ (fun _ hx => congrFun hv ⟨_,(hU _ hx).1⟩)

lemma affine_le (ho : IsOpen B) (hf : stable B E f) (hg : stable B E g) :
    LinearMap.range (affine B f g) ≤ core ho E := by
  rintro _ ⟨v,rfl⟩
  change view B (Snapshot.eval f g v) ∈ core ho E
  apply (mem_core ho).mpr
  have h := (hf.linear hg ho (v 0) (v 1)).linear (stable.const B E (v 2)) ho 1 1
  unfold Snapshot.eval
  simpa only [one_mul] using h

lemma lower (ho : IsOpen B) [FiniteDimensional ℝ (core ho E)]
    (hf : stable B E f) (hg : stable B E g) (hp : p ∈ B) (hr : regular f g p) :
    3 ≤ Module.finrank ℝ (core ho E) := by
  have h := Submodule.finrank_mono (affine_le ho hf hg)
  rw [LinearMap.finrank_range_of_inj (affine_injective hf.spatial.1 hg.spatial.1 ho hp hr)] at h
  simpa using h

def family (B : Set Point) (f g w : Scalar) : Coeff 4 →ₗ[ℝ] (B → ℝ) where
  toFun v x := v 0 * f x + v 1 * g x + v 2 + v 3 * w x
  map_add' v z := by funext x; simp only [Pi.add_apply];ring
  map_smul' c v := by funext x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

lemma family_iff :
    view B a ∈ LinearMap.range (family B f g w) ↔ FourSpace B f g w a := by
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v 0,v 1,v 2,v 3,fun _ hx => (congrFun hv ⟨_,hx⟩).symm⟩
  rintro ⟨r,s,d,j,h⟩
  exact ⟨![r,s,d,j],funext fun x => (h x x.property).symm⟩


lemma stable.includes (hf : stable B E f)
    (he : ∀ x ∈ B, ∀ y ∈ B, arcs B a b x y → E x y) :
    stable B (arcs B a b) f :=
  fun n => ⟨(hf n).1,fun x hx y hy hxy => (hf n).2 x hx y hy (he x hx y hy hxy)⟩

lemma fibre_includes : ∀ x ∈ B, ∀ y ∈ B, arcs B a b x y → fibres a b x y :=
  fun _ _ _ _ hy => (pair_eq_iff.mpr (on_arc hy).2).symm

/-- A candidate space of dimension at most four contains the whole
Laplacian-stable core. This also applies to any further identifications
of the connected components. -/
theorem bound (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : obstruction (u t) (u s) p ≠ 0)
    (he : ∀ x ∈ B, ∀ y ∈ B, arcs B a b x y → E x y) :
    FiniteDimensional ℝ (core h.dom E) ∧ Module.finrank ℝ (core h.dom E) ≤ 4 := by
  obtain ⟨w,_,hh⟩ := h.four_space ht hs hp hn
  have hi : core h.dom E ≤ LinearMap.range (family B (u t) (u s) w) := by
    rintro _ ⟨f,hf,rfl⟩
    exact family_iff.mpr ((hh f).mp (hf.includes he).space)
  have hu := LinearMap.finrank_range_le (family B (u t) (u s) w)
  have hv : Module.finrank ℝ (Coeff 4) = 4 := by simp [Coeff]
  exact ⟨Submodule.finiteDimensional_of_le hi,(Submodule.finrank_mono hi).trans (hu.trans_eq hv)⟩

theorem spatial_bound (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : obstruction (u t) (u s) p ≠ 0) :
    ∃ S : Submodule ℝ (B → ℝ), FiniteDimensional ℝ S ∧ Module.finrank ℝ S ≤ 4 ∧
      ∀ c, Space B a b c ↔ view B c ∈ S := by
  obtain ⟨w,_,hh⟩ := h.four_space ht hs hp hn
  have hu := LinearMap.finrank_range_le (family B (u t) (u s) w)
  exact ⟨_,inferInstance,hu.trans_eq (by simp [Coeff]),fun c => (hh c).trans family_iff.symm⟩

variable {J : Set ℝ}

theorem dimension_bound (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : obstruction (u t) (u s) p ≠ 0)
    (he : ∀ x ∈ B, ∀ y ∈ B, arcs B a b x y → E x y)
    (hb : ∀ t ∈ I, descends B E (u t))
    (hi : IsOpen J) (hc : IsPreconnected J) (hj : J.Nonempty) :
    ∃ d : ℕ, (d = 3 ∨ d = 4) ∧ Dimension B J (solves B E J) d := by
  obtain ⟨hfd,hu⟩ := bound h ht hs hp hn he
  have hf : solves B E I u := ⟨h.heat,hb⟩
  have hl := lower h.dom (hf.slice h.dom h.time ht) (hf.slice h.dom h.time hs) hp
    (first_regular (wedge_first (obstruction_ne hn)))
  exact ⟨_,by omega,dimension h.dom E hi hc hj⟩


theorem nondegenerate (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : obstruction (u t) (u s) p ≠ 0)
    (hi : IsOpen J) (hc : IsPreconnected J) (hj : J.Nonempty) :
    (∃ d : ℕ, (d = 3 ∨ d = 4) ∧ Dimension B J (fun v =>
      ClassicalOn B J v ∧ ∀ r ∈ J, basicOnArcs a b B (v r)) d) ∧
    ((∀ t ∈ I, basicOnFibres a b B (u t)) →
      ∃ d : ℕ, (d = 3 ∨ d = 4) ∧ Dimension B J (fun v =>
        ClassicalOn B J v ∧ ∀ r ∈ J, basicOnFibres a b B (v r)) d) := by
  constructor
  · have he : solves B (arcs B a b) J = fun v =>
        ClassicalOn B J v ∧ (∀ r ∈ J, basicOnArcs a b B (v r)) := by
      funext v
      simp only [solves,arcs_iff]
    rw [← he]
    exact dimension_bound h ht hs hp hn (fun _ _ _ _ hx => hx)
      (fun _ hr => arcs_iff.mpr (h.basic _ hr)) hi hc hj
  intro hw
  exact dimension_bound h ht hs hp hn fibre_includes hw hi hc hj

end FiniteHeat
end Heat.Flows
