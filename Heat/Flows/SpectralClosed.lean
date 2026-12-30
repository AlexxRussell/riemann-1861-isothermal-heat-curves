module

public import Heat.Flows.SpectralExchange

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
open scoped Topology
variable {p : Labels} {U : Set Labels} {t : ℝ}

variable {K : Pick} {R : Rows} {i : Fin 4} {k : ℕ}

open Bivariate Heat.Helmholtz.Fiber.Order Reduced.Flat


def ClosedAt (R : Rows) (p : Labels) :=
  ∀ t : ℝ, ∃ (G : Words → Row p) (T : Bool → Table p) (v : Bool → Labels),
    (∀ w, Shows (G w) (fun q => read t (R q w))) ∧
    ∀ b w, G (b :: w) = cov (v b) (T b) (G w)

def Slot.germ (G : Words → Row p) : Slot → Row p
  | word w => G w
  | fill v => fun i => scalar p (v i)

def matrix (K : Pick) (G : Words → Row p) := Matrix.of fun i => (K i).germ G

lemma displays {G : Words → Row p}
    (hg : ∀ w, Shows (G w) (fun q => read t (R q w))) :
    Displays (matrix K G) (fun q => table t (pack K (R q))) := by
  intro i
  simp_rw [table_pack]
  change Shows ((K i).germ G) _
  cases K i with
  | word w => exact hg w
  | fill v =>
    intro j
    simp only [Slot.output,read,eval_C]
    rfl

def Gap (K : Pick) (k : ℕ) := k ≤ 3 ∧ ∀ i, (K i).fee ≠ 2*k

lemma Gap.short (g : Gap K k) (hi : i ∈ rowsBelow K k) :
    ∃ w, K i = Slot.word w ∧ w.length < k := by
  have h := g.1
  change (K i).fee < 2*k at hi
  cases he : K i with
  | word w =>
    rw [he,Slot.fee] at hi
    exact ⟨w,rfl,by omega⟩
  | fill v =>
    rw [he,Slot.fee] at hi
    omega

lemma Gap.high (g : Gap K k) (hi : i ∉ rowsBelow K k) : 2*k < (K i).fee :=
  lt_of_le_of_ne (not_lt.mp hi) (g.2 _).symm

end Spectral
end Heat.Flows
