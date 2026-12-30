module

public import Heat.Helmholtz.WaveSingle

@[expose] public section

/-! The augmented homogeneous tests have exact real dimension zero or two. In the two-dimensional case a single complex amplitude parametrizes them at every order. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


variable {a : ℂ} {V : Direction}

def Usable (G : Fin 3 → germs p) (a : ℂ) := (leading (Conic.roots G)).eval a ≠ 0

lemma usable (hs : Valid s) : ∃ a, Usable G a :=
  (eventually_eval_ne_zero_cofinite hs.leading_ne).exists

lemma no_pair (hs : Valid s) (ha : Usable G a) (hn : 12 ≤ n)
    (hh : ¬ Single s) : chosen n a G = ⊥ := by
  have ht := reciprocal_table (fun k _ => principal_degree (adj G) k) ha
  apply regular_zero ht hn
  exact fun _ => not_not.mp fun he => hh (single_of_exception hs he)

lemma exact_two (hs : Valid s) (ha : Usable G a) (hn : 12 ≤ n)
    (hw : Isotropic w) (hv : V ≠ 0) (hk : SymbolKernel G w V) :
    FiniteDimensional ℝ (chosen n a G) ∧ Module.finrank ℝ (chosen n a G) = 2 ∧
    Function.Bijective (modes hk hw hn a) := by
  obtain ⟨hf,hd,_⟩ := hs.bound ha hn
  let : FiniteDimensional ℝ (chosen n a G) := hf
  have he := hd.antisymm (lower_bound hk hw hn a hv)
  have hi := modes_injective hk hw hn a hv
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ (chosen n a G) := by simp [he]
  exact ⟨hf,he,hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

def Sharp (s : Invertible.Sheet G) :=
  (∃ a, Usable G a) ∧
  (¬ Single s → ∀ a, Usable G a → ∀ n ≥ 12, chosen n a G = ⊥) ∧
  (Single s → ∃ w V, ∃ hw : Isotropic w, V ≠ 0 ∧ ∃ hk : SymbolKernel G w V,
    ∀ a, Usable G a → ∀ n, ∀ hn : 12 ≤ n,
      FiniteDimensional ℝ (chosen n a G) ∧ Module.finrank ℝ (chosen n a G) = 2 ∧
      Function.Bijective (modes hk hw hn a))

theorem sharp (hs : Valid s) : Sharp s := by
  refine ⟨usable hs,fun hh _ ha _ hn => no_pair hs ha hn hh,?_⟩
  intro hh
  obtain ⟨w,V,hw,hv,hk⟩ := hh.kernel hs
  exact ⟨w,V,hw,hv,hk,fun _ ha _ hn => exact_two hs ha hn hw hv hk⟩

end Heat.Helmholtz.Wave
