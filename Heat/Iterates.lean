module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Finite propagation for a sequence of commutators

This file proves the combinatorial cutoff and the abstract propagation step.
For the application, the hypotheses on J are supplied by the filtration of
leading derivative monomials of the spatial differential ideals.
-/

namespace Heat

/-- In a run of seven fresh monomials the first column could use degrees
two and three, and the other column could use only degrees two through five.
This would give an injection from seven positions into six. -/
theorem no_seven (col deg : ℕ → ℕ)
    (size : ∀ i < 7, col i < 2 ∧ 2 ≤ deg i ∧ deg i ≤ i + 3)
    (decr : ∀ i j, i < j → j < 7 → col i = col j → deg j < deg i) : False := by
  have h0 := size 0 (by decide)
  have h1 := size 1 (by decide)
  have h2 := size 2 (by decide)
  have first : ∀ i < 7, col i = col 0 → deg i ≤ 3 := by
    intro i hi e
    by_cases h : i = 0
    · subst i; exact h0.2.2
    have d := decr 0 i (by omega) hi e.symm
    omega
  have second : ∀ i < 7, col i ≠ col 0 → deg i ≤ 5 := by
    intro i hi e
    have h := size i hi
    by_cases small : i ≤ 2
    · omega
    by_cases e1 : col 1 = col i
    · have d := decr 1 i (by omega) hi e1
      omega
    by_cases e2 : col 2 = col i
    · have d := decr 2 i (by omega) hi e2
      omega
    have d1 := decr 0 1 (by decide) (by decide) (by omega)
    have d2 := decr 1 2 (by decide) (by decide) (by omega)
    omega
  let encode : Fin 7 → Fin 6 := fun i =>
    ⟨if col i = col 0 then deg i - 2 else deg i, by
      split
      · rename_i e
        have hb := first i i.isLt e
        omega
      · rename_i e
        have hb := second i i.isLt e
        omega⟩
  have inj : Function.Injective encode := by
    intro i j e
    have eq := congrArg Fin.val e
    change (if col i = col 0 then deg i - 2 else deg i) =
      (if col j = col 0 then deg j - 2 else deg j) at eq
    have hi := size i i.isLt
    have hj := size j j.isLt
    have data : col i = col j ∧ deg i = deg j := by
      split at eq <;> split at eq
      · omega
      · rename_i a b
        have h := first i i.isLt a
        omega
      · rename_i a b
        have h := first j j.isLt b
        omega
      · omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with a | a | a
    · exact False.elim ((ne_of_lt (decr i j a j.isLt data.1)) data.2.symm)
    · exact a
    · exact False.elim ((ne_of_lt (decr j i a i.isLt data.1.symm)) data.2)
  have h := Fintype.card_le_of_injective encode inj
  simp only [Fintype.card_fin] at h
  omega

variable {V : Type} [AddCommGroup V]

/-- The sequence is indexed from the original operator. -/
def brackets (P L : V → V) : ℕ → V → V
  | 0 => P
  | j + 1 => fun x => brackets P L j (L x) - L (brackets P L j x)

def killed (P L : V → V) (j : ℕ) (x : V) : Prop :=
  ∀ i ≤ j, brackets P L i x = 0

/-- J j a b records membership of a leading monomial with powers (a,b)
in the j-th stage. Only the comparison between the two columns is needed. -/
structure Growth (P L : V → V) (J : ℕ → ℕ → ℕ → Prop) : Prop where
  persist : ∀ i j a b b', i ≤ j → b ≤ b' → J i a b → J j a b'
  step : ∀ i < 7, (¬ ∀ x, killed P L i x → killed P L (i+1) x) →
    ∃ a b : ℕ, a < 2 ∧ 2 ≤ a+b ∧ a+b ≤ i+3 ∧ J (i+1) a b ∧ ¬ J i a b

theorem some_stable {P L : V → V} {J : ℕ → ℕ → ℕ → Prop} (h : Growth P L J) :
    ∃ j < 7, ∀ x, killed P L j x → killed P L (j+1) x := by
  classical
  by_contra none
  have fresh : ∀ i : ℕ, ∃ a b : ℕ, i < 7 →
      a < 2 ∧ 2 ≤ a+b ∧ a+b ≤ i+3 ∧ J (i+1) a b ∧ ¬ J i a b := by
    intro i
    by_cases hi : i < 7
    · obtain ⟨a,b,hab⟩ := h.step i hi (fun he => none ⟨i,hi,he⟩)
      exact ⟨a,b,fun _ => hab⟩
    · exact ⟨0,0,fun h' => (hi h').elim⟩
  have ha : ∀ i, ∃ a, ∃ b : ℕ, i < 7 →
      a < 2 ∧ 2 ≤ a+b ∧ a+b ≤ i+3 ∧ J (i+1) a b ∧ ¬ J i a b := fresh
  let a := fun i => Classical.choose (ha i)
  let b := fun i => Classical.choose (Classical.choose_spec (ha i))
  have hr : ∀ i, i < 7 → a i < 2 ∧ 2 ≤ a i + b i ∧ a i + b i ≤ i+3 ∧
      J (i+1) (a i) (b i) ∧ ¬ J i (a i) (b i) :=
    fun i => Classical.choose_spec (Classical.choose_spec (ha i))
  refine no_seven a (fun i => a i + b i) ?_ ?_
  · intro i hi
    obtain ⟨h₁,h₂,h₃,_⟩ := hr i hi
    exact ⟨h₁,h₂,h₃⟩
  · intro i j hij hj he
    have hm := (hr i (by omega)).2.2.2.1
    rw [he] at hm
    have hlt : b j < b i := by
      by_contra hf
      exact (hr j hj).2.2.2.2 (h.persist (i+1) j (a j) (b i) (b j)
        (by omega) (by omega) hm)
    omega

private theorem initial_brackets {P L : V → V} {a : V} (hl : L 0 = 0)
    (h : ∀ i ≤ 8, P (L^[i] a) = 0) (j k : ℕ) (hj : j + k ≤ 8) :
    brackets P L j (L^[k] a) = 0 := by
  induction j generalizing k with
  | zero => exact h k (by omega)
  | succ j ih =>
    change brackets P L j (L (L^[k] a)) - L (brackets P L j (L^[k] a)) = 0
    rw [← Function.iterate_succ_apply' L k a, ih (k+1) (by omega),
        ih k (by omega), hl, sub_zero]

/-- The finite propagation step, conditional on the leading monomial bounds
and growth supplied by the differential operator argument. -/
theorem iterate_closure {P L : V → V} {a : V} {J : ℕ → ℕ → ℕ → Prop}
    (hl : L 0 = 0) (hg : Growth P L J)
    (h : ∀ i ≤ 8, P (L^[i] a) = 0) : ∀ i : ℕ, P (L^[i] a) = 0 := by
  obtain ⟨j,hj,st⟩ := some_stable hg
  have hs : ∀ k : ℕ, killed P L j (L^[k] a) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      exact initial_brackets hl h i 0 (by omega)
    | succ k ih =>
      intro i hi
      have e := st _ ih (i+1) (by omega)
      change brackets P L i (L (L^[k] a)) - L (brackets P L i (L^[k] a)) = 0 at e
      rw [ih i hi, hl, sub_zero] at e
      rw [Function.iterate_succ_apply' L k a]
      exact e
  exact fun i => hs i 0 (Nat.zero_le _)

end Heat
