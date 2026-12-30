module

public import Heat.Flows.EnergyForm

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (L : ℕ → H →L[ℝ] ℝ) {m n : ℕ} {x y : H}

omit [CompleteSpace H] in
lemma sub_cost (n : ℕ) (x y : H) :
    cost L n (x-y) = cost L n x - 2*form L n x y + cost L n y := by
  simp only [←diagonal,map_sub]
  change form L n x x - form L n y x - (form L n x y - form L n y y) = _
  rw [symmetric L n y x]
  ring

/-- The gap in the two quadratic forms controls the strong
difference, even when the rows have unbounded total energy. -/
theorem gap (h : m ≤ n) (x : H) :
    ‖resolvent L n x - resolvent L m x‖^2 ≤
      ⟪x,resolvent L m x⟫ - ⟪x,resolvent L n x⟫ := by
  apply (lower L m _).trans
  rw [sub_cost,symmetric L m,solve,energy]
  have hh := cost_mono L h (resolvent L n x)
  rw [energy] at hh
  linarith

theorem decreasing (x : H) : Antitone (fun n => ⟪x,resolvent L n x⟫) := by
  intro m n h
  exact sub_nonneg.mp ((sq_nonneg _).trans (gap L h x))

theorem nonneg (n : ℕ) (x : H) : 0 ≤ ⟪x,resolvent L n x⟫ := by
  rw [←energy]
  exact (sq_nonneg _).trans (lower L n _)

theorem strong_cauchy (x : H) : CauchySeq (fun n => resolvent L n x) := by
  have hb : BddBelow (Set.range fun n => ⟪x,resolvent L n x⟫) :=
    ⟨0,by rintro _ ⟨n,rfl⟩; exact nonneg L n x⟩
  have h := Metric.cauchySeq_iff'.mp (tendsto_atTop_ciInf (decreasing L x) hb).cauchySeq
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := h (ε^2) (by positivity)
  refine ⟨N,fun n hn => ?_⟩
  have he := hN n hn
  rw [dist_comm,Real.dist_eq] at he
  rw [dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le <|
    (gap L hn x).trans_lt ((le_abs_self _).trans_lt he)

end Energy
end Heat.Flows
