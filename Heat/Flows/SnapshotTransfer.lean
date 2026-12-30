module

public import Heat.Flows.SnapshotPencil
public import Heat.Flows.FlatClassification

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}


open FiniteHeat

lemma Pencil.shrink (h : Pencil B a b A H W) (ho : IsOpen U) (hs : U ⊆ B) :
    Pencil U a b A H W :=
  ⟨Reduced.Flat.shrink h.chart ho hs,fun _ hz => h.base _ (image_mono hs hz),
    fun _ hz => h.line _ (image_mono hs hz),fun _ hz => h.drift _ (image_mono hs hz),
    fun _ hz => h.ne _ (hs hz)⟩

/-- The two smooth labels can be used for descent, even when the
analytic coordinates used in a calculation are different. -/
def Transfer (B U : Set Point) (a b f g : Scalar) :=
  ∀ T ⊆ U, ∀ E, Six.Pencil.Fits B a b E → Six.Pencil.Fits T f g E

lemma System.transfer (h : System B I a b u)
    (ht : t ∈ I) (hs : s ∈ I) (hp : p ∈ B)
    (hu : U ⊆ B) (hr : ∀ z ∈ U, regular (u t) (u s) z) :
    ∃ V ∈ 𝓝 p, Transfer B (U ∩ V) a b (u t) (u s) := by
  obtain ⟨V,hv,hv'⟩ := h.toChart.near_diagonal hp
  refine ⟨V,hv,?_⟩
  intro T hT E he
  have sub : T ⊆ B := fun _ hz => hu (hT hz).1
  constructor
  · intro y hy z hz hzy
    apply he.lower _ (sub hy) _ (sub hz)
    rw [arcs,(h.change ht hs (sub hy) (hr _ (hT hy).1)).1]
    exact arc_subset sub hy hzy
  intro y hy z hz he'
  have hzy := hv' y (hT hy).2 z (hT hz).2 (he.upper y (sub hy) z (sub hz) he')
  exact pair_eq_iff.mpr
    ⟨h.basic t ht y (sub hy) y (mem_arc _ _ (sub hy)) z hzy,
     h.basic s hs y (sub hy) y (mem_arc _ _ (sub hy)) z hzy⟩

structure Local (B U : Set Point) (a b f g : Scalar) (A H : Labels → Point)
    (W : Labels → Labels) (p : Point) : Prop where
  sub : U ⊆ B
  conn : IsPreconnected U
  mark : p ∈ U
  pencil : Pencil U f g A H W
  transfer : Transfer B U a b f g
  center : A (pair f g p) = gram f g p
  secant : ∃ y ∈ arc f g B p, H (pair f g p) = gram f g y - gram f g p

lemma Local.patch (h : Local B U a b f g A H W p) (he : Six.Pencil.Fits B a b E) :
    Reduced.Patch B U E f g A H W 0 := ⟨h.pencil.chart,h.sub,(h.transfer U Subset.rfl E he).lower⟩

end Snapshot
end Heat.Flows
