module

public import Heat.Helmholtz.ConicInterpolation

@[expose] public section

/-! Complexifying the readings does not double the bound for real homogeneous jets. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Complex

variable {p : Point} {d n : ℕ} {f g : germs p} {H G : Fin 3 → germs p}

def Sound (d : ℕ) (f : germs p) :=
  ∀ k < d, f ∈ vanish p k ∧ TraceFree k f

lemma sound (hf : f ∈ vanish p n) (ht : TraceFree n f) : Sound (n+1) f :=
  fun k hk => ⟨restrict hf (by omega),fun j hj => ht j (by omega)⟩

lemma Sound.next (h : Sound (d+1) f) (u : Point) : Sound d (diff u f) :=
  fun k hk => ⟨lower (h (k+1) (by omega)).1 _,(h (k+1) (by omega)).2.diff _⟩

lemma separate (d : ℕ) (hf : Sound d f) (hg : Sound d g)
    (he : ∀ P : RingC, P.natDegree ≤ 2*d → form d f P + I * form d g P = 0) :
    f ∈ vanish p d ∧ g ∈ vanish p d := by
  induction d generalizing f g with
  | zero =>
    have h := he (Polynomial.X^0) (by simp)
    rw [form_X,form_X,moment,moment,ev,ev] at h
    exact ⟨zero_jet.mpr (by simpa using congrArg Complex.re h),
      zero_jet.mpr (by simpa using congrArg Complex.im h)⟩
  | succ d ih =>
    have hx := hf d (by omega)
    have hy := hg d (by omega)
    have h (j : Fin 3) : diff (axis j) f ∈ vanish p d ∧ diff (axis j) g ∈ vanish p d := by
      apply ih (hf.next _) (hg.next _)
      intro P hp
      rw [← symbol hx.2 j hp,← symbol hy.2 j hp]
      exact he _ ((deg_mul hp (coord_degree j)).trans (by omega))
    exact ⟨full_jet hx.1 (h 0).1 (h 1).1 (h 2).1,full_jet hy.1 (h 0).2 (h 1).2 (h 2).2⟩

def single (j : Fin 3) (P : RingC) : Row := fun i => if i = j then P else 0

lemma pair_single (d : ℕ) (H : Fin 3 → germs p) (j : Fin 3) (P : RingC) :
    pairing d H (single j P) = form d (H j) P := by
  rw [pairing_apply,Finset.sum_eq_single j]
  · simp [single]
  · intro i _ h
    simp [single,h]
  simp

lemma bound_single (j : Fin 3) {P : RingC} (h : P.natDegree ≤ d) :
    Bounded d (single j P) := by
  intro i
  by_cases he : i = j
  · simpa [single,he] using h
  simp [single,he]

theorem separate_pair (hh : Layer n H) (hg : Layer n G)
    (hz : Kills (n+1) (pairing (n+1) H + I • pairing (n+1) G)) :
    ∀ i, H i ∈ vanish p (n+1) ∧ G i ∈ vanish p (n+1) := by
  intro i
  apply separate _ (sound (hh.van i) (hh.harmonic i)) (sound (hg.van i) (hg.harmonic i))
  intro P hp
  have he := hz _ (bound_single i hp)
  rwa [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,pair_single,pair_single] at he

end Heat.Helmholtz.Conic
