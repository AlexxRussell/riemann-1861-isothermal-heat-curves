module

public import Heat.Flows.SnapshotRestriction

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

open FiniteHeat Reduced
variable {T : Set Point}


/-- One local calculation bounds the global solution space on every
connected open domain through the mark. -/
def BoundSix (a b : Scalar) (p : Point) :=
  ∀ T : Set Point, ∀ ho : IsOpen T, IsPreconnected T → p ∈ T →
    ∀ E, Six.Pencil.Fits T a b E → FiniteDimensional ℝ (core ho E) ∧
      Module.finrank ℝ (core ho E) ≤ 6

lemma BoundSix.heat (h : BoundSix a b p) (ho : IsOpen T) (hc : IsPreconnected T)
    (hp : p ∈ T) (he : Six.Pencil.Fits T a b E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hn : I.Nonempty) :
    FiniteDimensional ℝ (Fields.space ho hi E) ∧ Module.finrank ℝ (Fields.space ho hi E) ≤ 6 ∧
      ∀ u, solves T E I u → ∃ v, solves T E univ v ∧ Agrees T I u v ∧
        (∀ t : ℝ, ∀ x ∈ T, AnalyticAt ℝ (Function.uncurry v) (t,x)) ∧
        ∀ w, solves T E univ w → Agrees T I u w → Agrees T univ w v := by
  obtain ⟨hf,hb⟩ := h T ho hc hp E he
  obtain ⟨hm,hr⟩ := Flat.finite_from_core ho hi hj hn hf
  exact ⟨hm,hr.trans_le hb,fun _ hu => continues ho E hi hj hn hu⟩

lemma BoundSix.excludes (h : BoundSix a b p) : ¬ Flat.InfiniteAt B a b p := by
  rintro ⟨T,_,ht,hc,hp,hinf⟩
  exact hinf (h.heat ht hc hp Six.Pencil.Fits.full isOpen_univ isPreconnected_univ univ_nonempty).1

namespace Local
variable (l : Local B U a b f g A H W p)
include l

lemma rich (hn : H (pair f g p) 2 ≠ 0) (he : ¬ ∃ k : ℝ, gram f g p = k • H (pair f g p))
    (hf : flat (remainder A H W 0 (pair f g p))) : Flat.Rich B a b p := by
  have hp := mem_image_of_mem (pair f g) l.mark
  exact l.transfer.rich l.sub (Flat.rich l.pencil.chart l.mark (l.pencil.base _ hp)
    (l.pencil.line _ hp) (l.pencil.drift _ hp) analyticAt_const hn he hf)

theorem definite (hd : 0 < disc (H (pair f g p)))
    (he : ¬ ∃ k : ℝ, gram f g p = k • H (pair f g p)) :
    (flat (remainder A H W 0 (pair f g p)) ↔ Flat.InfiniteAt B a b p) ∧
    (Flat.InfiniteAt B a b p ↔ Flat.Rich B a b p) ∧
    (¬ flat (remainder A H W 0 (pair f g p)) ↔ BoundSix a b p) := by
  have hf := l.rich (last_ne (sub_pos.mp hd)) he
  have hb : ¬ flat (remainder A H W 0 (pair f g p)) → BoundSix a b p :=
    fun hr _ ho hc hx _ he => l.finite ho hc hx he hd hr
  have hi (h : Flat.InfiniteAt B a b p) : flat (remainder A H W 0 (pair f g p)) := by
    by_contra hn
    exact (hb hn).excludes h
  exact ⟨⟨fun h => (hf h).infinite,hi⟩,⟨hf ∘ hi,Flat.Rich.infinite⟩,
    ⟨hb,fun hm ht => hm.excludes (hf ht).infinite⟩⟩

end Local

end Snapshot
end Heat.Flows
