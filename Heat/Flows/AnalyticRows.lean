module

public import Heat.Flows.AnalyticRatios

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

variable (U : Region) (K : Type) [Field K] [Algebra (RingOf U) K] [IsFractionRing (RingOf U) K]

variable {n : ℕ}

/-- A pointwise linear relation can be tested before passing to the
fraction field. Its coefficients need not be continuous. -/
def kernelRows (c : U.space → Fin n → ℝ) : Submodule (RingOf U) (Fin n → RingOf U) where
  carrier := {v | ∀ x, ∑ i, (v i).val x * c x i = 0}
  zero_mem' := fun _ => by simp
  add_mem' := by
    intro v w hv hw x
    change ∑ i, ((v i).val x + (w i).val x) * c x i = 0
    simp only [add_mul,Finset.sum_add_distrib,hv x,hw x,zero_add]
  smul_mem' := by
    intro r v hv x
    change ∑ i, r.val x * (v i).val x * c x i = 0
    simp only [mul_assoc,←Finset.mul_sum,hv x,mul_zero]

def liftRows (v : Fin n → RingOf U) (i : Fin n) := embed U K (v i)

theorem clear_span {S : Set (Fin n → RingOf U)}
    {L : Submodule (RingOf U) (Fin n → RingOf U)} (hs : S ⊆ L)
    {v : Fin n → K} (hv : v ∈ Submodule.span K (liftRows U K '' S)) :
    ∃ b : RingOf U, embed U K b ≠ 0 ∧
      ∃ f ∈ L, ∀ i, embed U K (f i) = embed U K b * v i := by
  induction hv using Submodule.span_induction with
  | mem v hh =>
    obtain ⟨w,hw,rfl⟩ := hh
    exact ⟨1,by simp,w,hs hw,fun i => by rw [map_one,one_mul];rfl⟩
  | zero => exact ⟨1,by simp,0,L.zero_mem,fun _ => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨b,hb,f,hf,he⟩ := hv
    obtain ⟨d,hd,g,hg,he'⟩ := hw
    refine ⟨b*d,by rw [map_mul];exact mul_ne_zero hb hd,_,L.add_mem (L.smul_mem d hf)
      (L.smul_mem b hg),fun i => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul,he,he']
    ring
  | smul c v _ hv =>
    obtain ⟨b,hb,f,hf,he⟩ := hv
    obtain ⟨a,d,hd,hc⟩ := QuotientRule.present (RingOf U) K c
    change embed U K a = c * embed U K d at hc
    refine ⟨b*d,by rw [map_mul];exact mul_ne_zero hb hd,_,L.smul_mem a hf,fun i => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,he,hc]
    ring

theorem proper (c : U.space → Fin n → ℝ) (hc : ∀ x, c x ≠ 0)
    {S : Set (Fin n → RingOf U)} (hs : S ⊆ kernelRows U c) :
    Submodule.span K (liftRows U K '' S) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  have hm (i : Fin n) : Pi.single i 1 ∈ Submodule.span K (liftRows U K '' S) := by simp [he]
  have hh (i : Fin n) : ∃ b : RingOf U, b ≠ 0 ∧ ∀ x, b.val x * c x i = 0 := by
    obtain ⟨b,hb,v,hv,heq⟩ := clear_span U K hs (hm i)
    refine ⟨b,fun hz => hb (by rw [hz,map_zero]),?_⟩
    have he' : v = Pi.single i b := by
      funext j
      apply injective U K
      rw [heq]
      by_cases h : j = i
      · subst j; simp
      simp [Pi.single_eq_of_ne h]
    subst v
    intro x
    have hx : ∑ j, (Pi.single (M := fun _ => RingOf U) i b j).val x * c x j = 0 := hv x
    rw [Finset.sum_eq_single i] at hx
    · simpa using hx
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    simp
  choose b hb hh' using hh
  have hn : (∏ i, b i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  obtain ⟨x,hx⟩ := nonvanishing hn
  apply hc x
  funext i
  have hbi : (b i).val x ≠ 0 := by
    intro h
    apply hx
    obtain ⟨a,ha⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    rw [ha]
    change (b i).val x * a.val x = 0
    rw [h,zero_mul]
  exact (mul_eq_zero.mp (hh' i x)).resolve_left hbi


/-- Arbitrarily many rows may be imposed. The same nonzero vector of
analytic fractions satisfies them all. -/
theorem relation (c : U.space → Fin n → ℝ) (hc : ∀ x, c x ≠ 0)
    {S : Set (Fin n → RingOf U)} (hs : S ⊆ kernelRows U c) :
    ∃ d : Fin n → K, d ≠ 0 ∧ ∀ v ∈ S, ∑ i, d i * embed U K (v i) = 0 := by
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (proper U K c hc hs)
  let d (i : Fin n) := L (Pi.single i 1)
  have he (v) : L v = ∑ i, d i * v i := by
    conv_lhs => rw [pi_eq_sum_univ' v,map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨d,?_,?_⟩
  · intro hd
    apply hL
    apply LinearMap.ext
    intro v
    rw [he,hd]
    simp
  intro v hv
  have hv' : L (liftRows U K v) = 0 :=
    hker (Submodule.subset_span (mem_image_of_mem _ hv))
  rwa [he] at hv'

end SpatialField
end Heat.Flows
