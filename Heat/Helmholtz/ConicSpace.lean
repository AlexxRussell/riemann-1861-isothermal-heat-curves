module

public import Heat.Helmholtz.ConicLinear

@[expose] public section

/-! The real homogeneous symbol space parametrized by its null-moment functionals. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {n : ℕ} {R : ℕ → Row} {S : Set Row} {L : Dual}
  {H G : Fin 3 → germs p}

lemma layer_add (hh : Layer n H) (hg : Layer n G) : Layer n (H+G) :=
  ⟨fun i => (hh.harmonic i).add (hg.harmonic i),
    fun i => (vanish p n).add_mem (hh.van i) (hg.van i)⟩

lemma layer_smul (hh : Layer n H) (r : ℝ) : Layer n (r • H) :=
  ⟨fun i => (hh.harmonic i).smul r,fun i => vanish_smul (hh.van i) r⟩

def space (p : Point) (n : ℕ) (R : ℕ → Row) (S : Set Row) : Submodule ℝ Dual where
  carrier := {L | Tests (n+1) R L ∧ Reads S L ∧ ∃ H : Fin 3 → germs p,
    Layer n H ∧ project p (n+1) H = L}
  zero_mem' := by
    refine ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,0,⟨fun _ _ _ => ?_,
      fun _ => (vanish p n).zero_mem⟩,map_zero _⟩
    simp [Line.lap]
  add_mem' := by
    rintro L K ⟨ht,hr,G,hg,he⟩ ⟨ht',hr',H,hh,he'⟩
    refine ⟨?_,?_,G+H,layer_add hg hh,by rw [map_add,he,he']⟩
    · intro k hk P hp
      rw [LinearMap.add_apply,ht k hk P hp,ht' k hk P hp,add_zero]
    intro U hu P hp
    rw [LinearMap.add_apply,hr U hu P hp,hr' U hu P hp,add_zero]
  smul_mem' := by
    rintro r L ⟨ht,hr,H,hh,he⟩
    refine ⟨?_,?_,r • H,layer_smul hh r,by rw [map_smul,he]⟩
    · intro k hk P hp
      rw [LinearMap.smul_apply,ht k hk P hp,smul_zero]
    intro U hu P hp
    rw [LinearMap.smul_apply,hr U hu P hp,smul_zero]

lemma mem_space : L ∈ space p n R S ↔
    Tests (n+1) R L ∧ Reads S L ∧ ∃ H : Fin 3 → germs p, Layer n H ∧ pairing (n+1) H = L := Iff.rfl

lemma pair_kernel (hh : Layer n H) : pairing (n+1) H = 0 ↔ ∀ i, H i ∈ vanish p (n+1) :=
  ⟨fun hz => raise hh (by rw [hz]; exact fun _ _ => rfl),pairing_vanish⟩

theorem partial_zero (h : Table R) (hd : 12 ≤ n) (hs : Short S) (hf : ∀ z, Regular S z) :
    space p n R S = ⊥ := by
  apply eq_bot_iff.mpr
  intro L hL
  obtain ⟨ht,hr,H,hh,rfl⟩ := mem_space.mp hL
  exact pairing_vanish (raise hh (family_kills h (by omega) hs hr ht hf))

end Heat.Helmholtz.Conic
