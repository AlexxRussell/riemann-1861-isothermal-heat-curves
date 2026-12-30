module

public import Heat.Flows.SpectralDisplay

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
open scoped Topology
variable {p : Labels} {U : Set Labels} {t : ℝ}


abbrev Words := List Bool
abbrev Rows := Labels → Words → Vec
def spanAt (R : Rows) (p : Labels) : Space := Submodule.span P (Set.range (R p))

def read (t : ℝ) (v : Vec) : RealRow := fun i => (v i).eval t
def table (t : ℝ) (A : PolyTable) : RealTable := (evalRingHom t).mapMatrix A

lemma table_det (t : ℝ) (A : PolyTable) : (table t A).det = A.det.eval t :=
  ((evalRingHom t).map_det A).symm

lemma table_row (t : ℝ) (A : PolyTable) (i) : table t A i = read t (A i) := rfl

lemma read_span {R : Rows} {I : Set (Fin 4)} {A : RealTable}
    (h : ∀ w, read t (R p w) ∈ part A I)
    {x : Vec} (hx : x ∈ spanAt R p) : read t x ∈ part A I := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    exact h _
  | zero =>
    rw [show read t 0 = 0 by ext i;simp [read]]
    exact (part A I).zero_mem
  | add v w _ _ hv hw =>
    rw [show read t (v+w) = read t v + read t w by ext i;simp [read]]
    exact (part A I).add_mem hv hw
  | smul c v _ hv =>
    rw [show read t (c • v) = c.eval t • read t v by ext i;simp [read]]
    exact (part A I).smul_mem _ hv

lemma maximal_of_span {R : Rows} {A : PolyTable} {D : Finset (Fin 4)}
    (ha : A.det ≠ 0)
    (h : ∀ t, (table t A).det ≠ 0 → ∃ I : Set (Fin 4), (∀ i ∈ I, i ∉ D) ∧
      ∀ w, read t (R p w) ∈ part (table t A) I) :
    Maximal (spanAt R p) D A := by
  intro B he i hi hx
  have hz : A.det * B.det = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero,eval_mul,← table_det,← table_det]
    by_cases hn : (table t A).det = 0
    · rw [hn,zero_mul]
    obtain ⟨I,hI,hg⟩ := h t hn
    have hv : table t B i ∈ part (table t A) I := read_span hg hx
    have hb (j) (hj : j ∈ I) : table t B j = table t A j := by
      rw [table_row,table_row,he j (hI j hj)]
    have hu := replace_zero hv hb (fun h' => hI i h' hi)
    rw [updateRow_eq_self] at hu
    rw [hu,mul_zero]
  exact (mul_eq_zero.mp hz).resolve_left ha

end Spectral
end Heat.Flows
