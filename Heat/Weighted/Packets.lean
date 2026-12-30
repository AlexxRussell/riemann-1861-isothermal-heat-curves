module

public import Heat.Weighted.Thermal
public import Heat.Flows.Modes

@[expose] public section

/-! Independent positive exponential modes. Any two nonzero coefficients
give a spanning witness everywhere, even where s vanishes. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {n : ℕ} {c : Fin n → ℝ} {I J : Set ℝ}

def freq (i : Fin n) : ℝ := i.val + 1
def rate (i : Fin n) : ℝ := 2 * freq i ^ 2
def packet (c : Fin n → ℝ) : Profile := fun t z =>
  ∑ i, c i * exp (freq i*z) * exp (rate i*t)

lemma freq_pos (i : Fin n) : 0 < freq i := by unfold freq; positivity

lemma freq_inj : Function.Injective (freq (n := n)) := by
  intro i j he
  simp only [freq,add_left_inj,Nat.cast_inj] at he
  exact Fin.ext he

lemma rate_inj : Function.Injective (rate (n := n)) := by
  intro i j he
  apply freq_inj
  unfold rate at he
  nlinarith [freq_pos i,freq_pos j]

lemma packet_derivative (c : Fin n → ℝ) (t z : ℝ) :
    HasDerivAt (packet c t) (packet (fun i => c i * freq i) t z) z := by
  refine HasDerivAt.fun_sum (A := fun i z => c i * exp (freq i*z) * exp (rate i*t))
    (A' := fun i => c i*freq i*exp (freq i*z)*exp (rate i*t)) ?_
  intro i _
  compute_derivative

lemma packet_deriv (c : Fin n → ℝ) (t : ℝ) :
    deriv (packet c t) = packet (fun i => c i * freq i) t :=
  funext fun z => (packet_derivative c t z).deriv

lemma packet_smooth (c : Fin n → ℝ) (t : ℝ) : ContDiff ℝ 2 (packet c t) := by
  apply ContDiff.sum (s := Finset.univ)
    (f := fun i z => c i * exp (freq i*z) * exp (rate i*t))
  intro i _
  fun_prop

theorem packet_heat (c : Fin n → ℝ) : OneDim (packet c) J I := by
  refine ⟨fun t _ _ _ => (packet_smooth c t).contDiffAt,?_⟩
  intro t _ z _
  rw [packet_deriv,packet_deriv]
  unfold packet
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum (A := fun i t => c i * exp (freq i*z) * exp (rate i*t))
    (A' := fun i => 2*(c i*freq i*freq i*exp (freq i*z)*exp (rate i*t))) ?_
  intro i _
  unfold rate
  compute_derivative

lemma relation (ho : IsOpen I) (hi : I.Nonempty) {z a b : ℝ}
    (h : ∀ t ∈ I, a * packet c t z + b * deriv (packet c t) z = 0) :
    ∀ i, c i ≠ 0 → a + b * freq i = 0 := by
  obtain ⟨t,ht⟩ := hi
  let U (i : Fin n) := (a + b*freq i) * (c i * exp (freq i*z))
  have he : ∀ᶠ τ in 𝓝 t, ∑ i, U i * exp (rate i * τ) = 0 := by
    filter_upwards [ho.mem_nhds ht] with τ hτ
    have hh := h _ hτ
    rw [packet_deriv] at hh
    unfold packet at hh
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib] at hh
    exact Eq.trans (Finset.sum_congr rfl (fun i _ => by unfold U;ring)) hh
  intro i hi'
  have hz := exp_unique Finset.univ rate U rate_inj he i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hi' (exp_ne_zero _))

theorem packet_spans (ho : IsOpen I) (hi : I.Nonempty) {i j : Fin n}
    (hne : i ≠ j) (hi' : c i ≠ 0) (hj' : c j ≠ 0) (z : ℝ) : JetSpans (packet c) I z := by
  unfold JetSpans
  by_contra! h
  have hz (t) (ht : t ∈ I) : packet c t z = 0 := by
    have he : ∀ τ ∈ I, -deriv (packet c t) z * packet c τ z +
        packet c t z * deriv (packet c τ) z = 0 := by
      intro τ hτ
      linear_combination h t ht τ hτ
    have h' := relation ho hi he
    apply mul_right_cancel₀ (sub_ne_zero.mpr (freq_inj.ne hne))
    linear_combination h' i hi' - h' j hj'
  have h₀ : ∀ t ∈ I, 1 * packet c t z + 0 * deriv (packet c t) z = 0 :=
    fun t ht => by simp [hz _ ht]
  simpa using relation ho hi h₀ i hi'

end Heat.Weighted
