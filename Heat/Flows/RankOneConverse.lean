module

public import Heat.Flows.RankOneForms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {m n b c e f u v w : ℝ}

lemma PairTest.rank_one_diagonal (h : PairTest 0 m n b c 0 e f u v w)
    (hm : m ≠ 0 ∨ n ≠ 0) : b = 0 ∧ c = 0 ∧ u = 0 := by
  rcases transverse_diagonal h.system with h₀|⟨he,hf,hw,hb⟩
  · exact h₀
  have h₀ := h.common ![0,n,-m] (by simp [M_mul])
    (by
      rw [N_mul]
      apply three_coords <;> simp [he,hf,hb])
    (by simp; ring)
    (by simp; linarith)
  have hn : n = 0 := congrFun h₀ 1
  have hm' : -m = 0 := congrFun h₀ 2
  exact (hm.elim (fun h => h (neg_eq_zero.mp hm')) (fun h => h hn)).elim

lemma PairTest.rank_one_single (h : PairTest 0 m n 0 0 0 e 0 0 v w) (he : e ≠ 0) :
    Listed (X 0 m n) (Y 0 0 0 e 0 0 v w) := by
  by_cases hw : w = 0
  · subst w
    have hn : n ≠ 0 := by
      intro hn
      subst n
      exact h.uses_last rfl
    exact normalize_square _ _ he hn
  have hm := (transverse_one h.system he).resolve_right hw
  subst m
  by_cases hn : n = 0
  · subst n
    have he' : X 0 0 0 = P.first true := by funext x; simp [X,P.first,P.squared]
    unfold PairTest at h
    rw [he'] at h ⊢
    exact Slices.listed h
  exact normalize_shift v he hn hw

/-- For a rank-one leading form, diagonalizing the transverse block
leaves no restriction on either linear term. -/
theorem PairTest.rank_one (h : PairTest 0 m n b c 0 e f u v w) :
    Listed (X 0 m n) (Y b c 0 e f u v w) := by
  by_cases hm : m ≠ 0 ∨ n ≠ 0
  · obtain ⟨rfl,rfl,rfl⟩ := h.rank_one_diagonal hm
    rcases eq_or_ne e 0 with rfl|he <;> rcases eq_or_ne f 0 with rfl|hf
    · exact normalize_linear _ _ h
    · have ht := rank_one_flip m n 0 0 0 f 0 v w
      exact ht.back (PairTest.rank_one_single (ht.test x_smooth poly_smooth h) hf)
    · exact h.rank_one_single he
    · have hh := transverse_nonzero h.system he hf hm
      subst f
      exact normalize_sphere v w he hm
  push Not at hm
  obtain ⟨rfl,rfl⟩ := hm
  have he : X 0 0 0 = P.first true := by funext x; simp [X,P.first,P.squared]
  unfold PairTest at h
  rw [he] at h ⊢
  exact Slices.listed h

end Quadratic.Axis
end Heat.Flows
