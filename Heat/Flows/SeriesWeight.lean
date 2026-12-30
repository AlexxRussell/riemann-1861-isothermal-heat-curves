module

public import Heat.Flows.SeriesWeave
public import Mathlib.Logic.Equiv.Nat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Series
open scoped RealInnerProductSpace lp
open InnerProductSpace TopologicalSpace


/-- The differences within one row of the dictionary have a growing
penalty. The code for that row still has geometrically decaying energy. -/
def weighted (i : ℕ) : Domain →L[ℝ] ℝ :=
  ((3:ℝ)/2)^(Nat.unpair i).2 • lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i

def finite (x : Domain) := Summable fun i => (weighted i x)^2

theorem finite_block (j : ℕ) : finite (blockCode j) := by
  unfold finite
  apply ((Scale.pair_strict j).injective.summable_iff ?_).mp
  · have hh := summable_geometric_of_lt_one (r := ((3:ℝ)/4)^2) (by norm_num) (by norm_num)
    refine hh.congr fun n => ?_
    change _ = (((3:ℝ)/2)^(Nat.unpair (Nat.pair j n)).2 * blockCode j (Nat.pair j n))^2
    rw [Nat.unpair_pair,at_pair]
    change _ = (((3:ℝ)/2)^n * ((2:ℝ)⁻¹)^n)^2
    rw [←mul_pow,←pow_mul,←pow_mul,mul_comm 2 n]
    norm_num
  intro i hi
  change (((3:ℝ)/2)^(Nat.unpair i).2 * blockCode j i)^2 = 0
  rw [off_pair hi,mul_zero,zero_pow (by decide : 2 ≠ 0)]

lemma finite.smul {x : Domain} (h : finite x) (c : ℝ) : finite (c • x) := by
  refine ((show Summable _ from h).mul_left (c^2)).congr fun i => ?_
  rw [map_smul,smul_eq_mul,mul_pow]

variable (L : ℕ → Domain →L[ℝ] ℝ)

def combine (i : ℕ) : Domain →L[ℝ] ℝ :=
  Sum.elim (repeatRows L) weighted (Equiv.natSumNatEquivNat.symm i)

lemma even (i : ℕ) : combine L (2*i) = repeatRows L i := by
  have he : 2*i = Equiv.natSumNatEquivNat (Sum.inl i) := rfl
  unfold combine
  rw [he,Equiv.symm_apply_apply]
  rfl

lemma odd (i : ℕ) : combine L (2*i+1) = weighted i := by
  have he : 2*i+1 = Equiv.natSumNatEquivNat (Sum.inr i) := rfl
  unfold combine
  rw [he,Equiv.symm_apply_apply]
  rfl

lemma finite_iff (x : Domain) :
    Summable (fun i => (combine L i x)^2) ↔ (∀ i, L i x = 0) ∧ finite x := by
  rw [←repeat_finite]
  constructor
  · intro hh
    have he := hh.comp_injective (show Function.Injective (fun n : ℕ => 2*n) by
      intro a b h; dsimp at h; omega)
    have ho := hh.comp_injective (show Function.Injective (fun n : ℕ => 2*n+1) by
      intro a b h; dsimp at h; omega)
    exact ⟨by simpa only [Function.comp_def,even] using he,
      by simpa only [Function.comp_def,odd,finite] using ho⟩
  rintro ⟨he,ho⟩
  apply Summable.even_add_odd
  · simpa only [even] using he
  simpa only [odd,finite] using ho

end Series
end Heat.Flows
