module

public import Heat.Helmholtz.ReducedGraph

@[expose] public section

/-! Lift a reduced analytic state to all profile entries and recover an ordinary local Helmholtz chart. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}

variable {k : ChartType} {b : Kind} {l : Fin 4}
  {y : Slot b → ℝ} {t : Slot b → germs o} {H : Family p}

def Genuine (k : ChartType) {b : Kind} (y : Slot b → ℝ) (o : Point) (t : Slot b → germs o) :=
  ∃ A B C, ∃ P : Recovery.Cover k A B C (rate (fill y) 0) (rate (fill y) 1)
    (rate (fill y) 2) o, Flag (record P).entries b ∧ (record P).entries ∘ keep b = t

lemma Genuine.regular (h : Genuine k y o t) (hv : ∀ j, evaluate o (t j) = y j) :
    Regular (fill y) := by
  obtain ⟨A,B,C,P,_,rfl⟩ := h
  have he : values (record P) ∘ keep b = y := funext hv
  exact he ▸ (regular b _).mpr (actual_regular (record P))

lemma represent (ha : ∀ j, state H j ∈ algebra s)
    (he : ∀ j, Send φ (entries H b j) (t j)) :
    ∃ w, Represents φ H w ∧ w ∘ keep b = t := by
  let w j := φ.map ⟨state H j,ha j⟩
  have hw : Represents φ H w := fun j => ⟨ha j,rfl⟩
  exact ⟨w,hw,funext fun j => (hw (keep b j)).eq (he j) rfl⟩

lemma reconstruct (ha : ∀ j, state H j ∈ algebra s)
    (he : ∀ j, Send φ (entries H b j) (t j))
    (hv : ∀ j, evaluate o (t j) = y j) (hr : Regular (fill y))
    (hf : Flag (state H) b) : Genuine H.k y o t := by
  obtain ⟨w,hw,rfl⟩ := represent ha he
  let z := evaluate o ∘ w
  have hz : z ∘ keep b = y := funext hv
  have hg : Regular z := (regular b z).mp (by rw [hz];exact hr)
  obtain ⟨A,B,C,P,hh⟩ := hw.genuine (y:=z) (fun _ => rfl) hg
  rw [←hz]
  exact ⟨A,B,C,P,hh.symm ▸ flag_send hw hf,congrArg (· ∘ keep b) hh⟩

def Accepted (L : SystemN (Slot b)) (Q : Finset (Poly (Slot b))) (y : Slot b → ℝ) :=
  Regular (fill y) ∧ Domain L y ∧ ∀ q ∈ Q, applyAt y q = 0

theorem finite (k l b) :
    ∃ L : SystemN (Slot b), ∃ Q : Finset (Poly (Slot b)), Graph L (atlas k l b) ∧
      (∀ R : Record k, Test R.cover.model l → Flag R.entries b →
        Accepted L Q (values R ∘ keep b)) ∧
      ∀ o y, Accepted L Q y ↔ ∃! t : Slot b → germs o,
        Solution L o y t ∧ Preserves L (atlas k l b) t ∧ Genuine k y o t := by
  obtain ⟨L,h,ha⟩ := graph k l b
  obtain ⟨Q,hQ⟩ := criterion h
  refine ⟨L,Q,h,fun R hr hf => ⟨(regular b _).mpr (actual_regular R),
    (hQ R.point _).mp (member h R hr hf)⟩,fun o y => ?_⟩
  unfold Accepted
  rw [←hQ o]
  constructor
  · rintro ⟨hr,hy⟩
    obtain ⟨t,ht,hp,φ,he⟩ := h.sends hy
    exact ⟨t,⟨ht,hp,reconstruct ha he ht.value hr (flag k l b)⟩,fun _ hh => ht.unique hh.1⟩
  rintro ⟨t,⟨ht,hp,hg⟩,_⟩
  exact ⟨hg.regular ht.value,h.certify ht hp⟩

end Reduced

end Heat.Helmholtz.Rational
