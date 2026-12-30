module

public import Heat.Helmholtz.ConicReciprocal

@[expose] public section

/-! A nonzero first-three minor and full projective rank imply determination independently of infinity. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {n m d k : ℕ} {a : ℂ} {R : ℕ → Row} {U V W : Row} {L : Dual}

lemma turn_entry (a : ℂ) (hu : Bounded n U) (hv : Bounded m V) (hw : Bounded k W)
    (i j l : Fin 3) :
    turn a (n+(m+k)) (U i * (V j*W l - V l*W j)) =
      turn a n (U i) * (turn a m (V j)*turn a k (W l)-turn a m (V l)*turn a k (W j)) := by
  rw [turn_mul a (hu i) ((natDegree_sub_le _ _).trans
    (max_le (deg_mul (hv j) (hw l)) (deg_mul (hv l) (hw j)))),map_sub,
    turn_mul a (hv j) (hw l),turn_mul a (hv l) (hw j)]

lemma turn_minor (a : ℂ) (hu : Bounded n U) (hv : Bounded m V) (hw : Bounded k W) :
    minor (vector a n U) (vector a m V) (vector a k W) = turn a (n+(m+k)) (minor U V W) := by
  rw [minor_formula,minor_formula,map_add,map_add,turn_entry a hu hv hw,
    turn_entry a hu hv hw,turn_entry a hu hv hw]
  rfl

def Degrees (R : ℕ → Row) := ∀ k ≤ 6, Bounded (2*(k+1)) (R k)

def AtInfinity (R : ℕ → Row) :=
  ∃ i ≤ 6, ∃ j ≤ 6, ∃ k ≤ 6,
    (minor (R i) (R j) (R k)).natDegree = 2*(i+1)+(2*(j+1)+2*(k+1))

structure Projective (R : ℕ → Row) : Prop where
  leading_ne : leading R ≠ 0
  finite : Full R
  infinity : AtInfinity R

lemma reciprocal_table (h : Degrees R) (ha : (leading R).eval a ≠ 0) :
    Table (reciprocal a R) := by
  refine ⟨fun k hk => vector_bound a (h k hk),?_⟩
  rw [leading,reciprocal,reciprocal,reciprocal,turn_minor a (h 0 (by omega)) (h 1 (by omega))
    (h 2 (by omega))]
  exact turn_degree (minor_degree (h _ (by omega)) (h _ (by omega)) (h _ (by omega))) ha

lemma reciprocal_full (a : ℂ) (h : Degrees R) (he : Full R) (hi : AtInfinity R) :
    Full (reciprocal a R) := by
  intro z
  by_cases hz : z = 0
  · subst z
    obtain ⟨i,hi,j,hj,k,hk,hm⟩ := hi
    refine ⟨i,hi,j,hj,k,hk,?_⟩
    rw [reciprocal,reciprocal,reciprocal,turn_minor a (h _ hi) (h _ hj) (h _ hk),turn_zero a _ hm]
    exact leadingCoeff_ne_zero.mpr (fun he => by rw [he,natDegree_zero] at hm; omega)
  obtain ⟨i,hi,j,hj,k,hk,hm⟩ := he (z⁻¹+a)
  refine ⟨i,hi,j,hj,k,hk,?_⟩
  rw [reciprocal,reciprocal,reciprocal,turn_minor a (h _ hi) (h _ hj) (h _ hk)]
  exact turn_ne (minor_degree (h _ hi) (h _ hj) (h _ hk)) hz hm

theorem Projective.kills (h : Projective R) (hr : Degrees R) (hd : 13 ≤ d) (ht : Tests d R L) :
    Kills d L := by
  obtain ⟨a,ha⟩ := (eventually_eval_ne_zero_cofinite h.leading_ne).exists
  exact kills_of_transport (full_kills (reciprocal_table hr ha)
    (reciprocal_full a hr h.finite h.infinity) hd (transport a hr ht))

theorem Projective.decisive {p : Point} {G : Fin 3 → germs p}
    (h : Projective (Conic.roots G)) : Decisive G :=
  fun hd ht => h.kills (fun k _ => principal_degree _ k) hd ht

theorem projective_unique {p : Point} {B : Set Point} {a b c d e f : Scalar} {μ ν ρ : ℝ}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b c μ ν ρ) (hs : Triple B d e f μ ν ρ)
    (h : Projective (Conic.roots (input ho hx ht))) (hj : Agree 12 a b c d e f p) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B :=
  Decisive.unique ho hc hx ht hs h.decisive hj

end Heat.Helmholtz.Conic
