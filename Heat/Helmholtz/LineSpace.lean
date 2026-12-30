module

public import Heat.Helmholtz.LineLinear
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

/-! The real vector space of first admissible fourth-order variations. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p u v t : Point} {q r : ℝ} {n : ℕ} {a b : germs p}
  {H V : Fin 3 → germs p} {A : Fin 3 × Fin 3 → germs p}

lemma vanish_smul (h : a ∈ vanish p n) (r : ℝ) : r • a ∈ vanish p n :=
  (vanish p n).mul_mem_left (const p r) h

lemma TraceFree.add (ha : TraceFree n a) (hb : TraceFree n b) : TraceFree n (a+b) := by
  intro k hk
  rw [lap_add]
  exact (vanish p _).add_mem (ha k hk) (hb k hk)

lemma smul_diff (r : ℝ) (v : Point) (a : germs p) : diff v (r • a) = r • diff v a := by
  simp [scalar]

lemma TraceFree.smul (ha : TraceFree n a) (r : ℝ) : TraceFree n (r • a) := by
  intro k hk
  have hl : lap (r • a) = r • lap a := by simp [lap,smul_diff,smul_add]
  rw [hl]
  exact vanish_smul (ha k hk) r

lemma expand_add {ι : Type*} (G H : ι → germs p) : expand (G+H) = expand G + expand H :=
  funext fun _ => diff_add _ _ _

lemma expand_smul {ι : Type*} (G : ι → germs p) (r : ℝ) : expand (r • G) = r • expand G :=
  funext fun _ => smul_diff _ _ _

lemma terms_add {ι : Type*} [Fintype ι] (M G H : ι → germs p) :
    terms M (G+H) = terms M G + terms M H := by
  simp only [terms,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma terms_smul {ι : Type*} [Fintype ι] (M H : ι → germs p) (r : ℝ) :
    terms M (r • H) = r • terms M H := by
  simp only [terms,Pi.smul_apply,mul_smul_comm,Finset.smul_sum]

def admissible (A : Fin 3 × Fin 3 → germs p) :
    Submodule ℝ (Fin 3 → germs p) where
  carrier := {H | Layer 3 H ∧ E₀ A H ∈ vanish p 3 ∧ E₁ A H ∈ vanish p 2 ∧ E₂ A H ∈ vanish p 1}
  zero_mem' := by
    refine ⟨⟨fun _ _ _ => ?_,fun _ => (vanish p 3).zero_mem⟩,?_⟩
    · simp [lap]
    simp [E₀,E₁,E₂,terms,expand]
  add_mem' := by
    rintro G H ⟨hg,g₀,g₁,g₂⟩ ⟨hh,h₀,h₁,h₂⟩
    refine ⟨⟨fun i => (hg.harmonic i).add (hh.harmonic i),
      fun i => (vanish p _).add_mem (hg.van i) (hh.van i)⟩,?_⟩
    simp only [E₀,E₁,E₂,expand_add,terms_add]
    exact ⟨(vanish p _).add_mem g₀ h₀,(vanish p _).add_mem g₁ h₁,(vanish p _).add_mem g₂ h₂⟩
  smul_mem' := by
    rintro r G ⟨hg,g₀,g₁,g₂⟩
    refine ⟨⟨fun i => (hg.harmonic i).smul r,fun i => vanish_smul (hg.van i) r⟩,?_⟩
    simp only [E₀,E₁,E₂,expand_smul,terms_smul]
    exact ⟨vanish_smul g₀ r,vanish_smul g₁ r,vanish_smul g₂ r⟩

def invisible (A : Fin 3 × Fin 3 → germs p) :
    Submodule ℝ (admissible A) where
  carrier := {H | ∀ i, H.val i ∈ vanish p 4}
  zero_mem' := fun _ => (vanish p 4).zero_mem
  add_mem' := fun {_ _} hg hh i => (vanish p _).add_mem (hg i) (hh i)
  smul_mem' := fun r _ hg i => vanish_smul (hg i) r

lemma mem_admissible : H ∈ admissible A ↔ Layer 3 H ∧ E₀ A H ∈ vanish p 3 ∧
    E₁ A H ∈ vanish p 2 ∧ E₂ A H ∈ vanish p 1 := Iff.rfl

lemma mem_invisible {G : admissible A} :
    G ∈ invisible A ↔ ∀ i, G.val i ∈ vanish p 4 := Iff.rfl

abbrev Residual (A : Fin 3 × Fin 3 → germs p) := (admissible A) ⧸ invisible A

end Heat.Helmholtz.Line
