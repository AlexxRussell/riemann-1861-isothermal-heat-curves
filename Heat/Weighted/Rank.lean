module

public import Heat.Weighted.Packets
public import Mathlib.Algebra.BigOperators.Field
public import Heat.Weighted.Vertical

@[expose] public section

/-! Exact snapshot dimension. Subtracting any one exponential term
leaves every coefficient at a different frequency recoverable. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {n : ℕ} {B : Set Point} {I : Set ℝ}

lemma rate_pos (i : Fin n) : 0 < rate i :=
  mul_pos zero_lt_two (sq_pos_of_pos (freq_pos i))

lemma exp_unique_ne (ho : IsOpen I) (hi : I.Nonempty) {a μ : ℝ} {b : Fin n → ℝ}
    (h : ∀ t ∈ I, ∑ i, b i * exp (rate i * t) = a * exp (μ*t))
    (i : Fin n) (hi' : rate i ≠ μ) : b i = 0 := by
  obtain ⟨t,ht⟩ := hi
  let u (j : Fin n) := rate j - μ
  have he : ∀ᶠ τ in 𝓝 t, ∑ j, b j * exp (u j * τ) = a := by
    filter_upwards [ho.mem_nhds ht] with τ hτ
    simp_rw [u,sub_mul,exp_sub,← mul_div_assoc]
    rw [← Finset.sum_div,h τ hτ,mul_div_cancel_right₀ _ (exp_ne_zero _)]
  have hd : ∀ᶠ τ in 𝓝 t, ∑ j, u j * b j * exp (u j * τ) = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with τ hτ
    have he' : HasDerivAt (fun v => ∑ j, b j * exp (u j * v))
        (∑ j, u j * b j * exp (u j * τ)) τ := by
      refine HasDerivAt.fun_sum (A := fun j v => b j * exp (u j * v))
        (A' := fun j => u j * b j * exp (u j * τ)) ?_
      intro j _
      compute_derivative
    exact he'.unique ((hasDerivAt_const τ a).congr_of_eventuallyEq hτ)
  have hu : Function.Injective u := fun _ _ he' => rate_inj (by simpa [u] using he')
  have hz := exp_unique Finset.univ u (fun j => u j * b j) hu hd i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hi')

def shape (i : Fin n) (x : Point) := H x * exp (freq i * s x)

def signal (n : ℕ) : ℝ → Scalar := heat (packet (fun _ : Fin n => 1)) 0

lemma signal_eq (n : ℕ) (t : ℝ) (x : Point) :
    signal n t x = ∑ i : Fin n, shape i x * exp (rate i*t) := by
  simp only [signal,heat,packet,one_mul,add_zero,Finset.mul_sum,shape,mul_assoc]

lemma shapes_independent (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper) (n : ℕ) :
    LinearIndependent ℝ (fun i : Fin n => fun x : B => shape i x.val) := by
  obtain ⟨p,hp⟩ := hn
  rw [Fintype.linearIndependent_iff]
  intro b hb i
  have he : ∀ᶠ z in 𝓝 (s p), ∑ j, b j * exp (freq j*z) = 0 := by
    filter_upwards [near_vertical ho hp] with z hz
    have h := congrFun hb (⟨vertical p z,hz⟩ : B)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,shape,
      H_vertical,s_vertical] at h
    apply mul_left_cancel₀ (H_pos (hB hp)).ne'
    rw [Finset.mul_sum,mul_zero]
    exact (Finset.sum_congr rfl (fun j _ => by ring)).trans h
  exact exp_unique Finset.univ freq b freq_inj he i (Finset.mem_univ i)

def snapshots (B : Set Point) (u : ℝ → Scalar) (t : ℝ) : B → ℝ := fun x => u t x.val

lemma snapshots_signal (B : Set Point) (n : ℕ) :
    snapshots B (signal n) =
      fun t => ∑ i : Fin n, exp (rate i*t) • (fun x : B => shape i x.val) := by
  funext t x
  simp only [snapshots,signal_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem exact_dimension (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (ht : IsOpen I) (hi : I.Nonempty) (n : ℕ) :
    Module.finrank ℝ (Submodule.span ℝ (snapshots B (signal n) '' I)) = n := by
  rw [snapshots_signal,exponential_span ht hi rate rate_inj,
    finrank_span_eq_card (shapes_independent ho hn hB n),Fintype.card_fin]

/-- At least n separated products are needed even if a stationary term is free. -/
theorem separated_bound (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (ht : IsOpen I) (hi : I.Nonempty) {m : ℕ} {u : Scalar} {f : Fin m → Scalar}
    {g : Fin m → ℝ → ℝ}
    (h : ∀ t ∈ I, ∀ x ∈ B, signal n t x = u x + ∑ j, g j t * f j x) : n ≤ m := by
  classical
  let w (i : Fin n) := fun x : B => shape i x.val
  let v (j : Fin m) := fun x : B => f j x.val
  let W := Submodule.span ℝ (range v)
  have hsub : Submodule.span ℝ (range w) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    by_contra hno
    obtain ⟨L,hL,hW⟩ := Submodule.exists_le_ker_of_notMem hno
    have he (t : ℝ) (ht' : t ∈ I) :
        ∑ j, L (w j) * exp (rate j*t) = L (fun x : B => u x.val) * exp (0*t) := by
      have hmem : snapshots B (signal n) t - (fun x : B => u x.val) ∈ W := by
        have hm : ∑ j, g j t • v j ∈ W := Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j))
        convert hm using 1
        funext x
        simp only [snapshots,Pi.sub_apply,h _ ht' _ x.property,Finset.sum_apply,
          Pi.smul_apply,smul_eq_mul,v,add_sub_cancel_left]
      have hz : L (snapshots B (signal n) t - (fun x : B => u x.val)) = 0 := hW hmem
      rw [map_sub,sub_eq_zero,snapshots_signal] at hz
      simpa only [map_sum,map_smul,smul_eq_mul,mul_comm,zero_mul,mul_zero,exp_zero,
        mul_one,one_mul,w] using hz
    exact hL (exp_unique_ne ht hi he i (rate_pos _).ne')
  have : Module.Finite ℝ W := Module.Finite.span_of_finite _ (Set.finite_range v)
  have ha := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card (shapes_independent ho hn hB n),Fintype.card_fin] at ha
  exact ha.trans ((finrank_range_le_card (R := ℝ) v).trans_eq (Fintype.card_fin _))

end Heat.Weighted
