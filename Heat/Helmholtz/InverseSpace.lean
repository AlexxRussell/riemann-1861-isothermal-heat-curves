module

public import Heat.Helmholtz.InverseSite

@[expose] public section

/-! The enlarged homogeneous solution space in the original moment coordinates. Transport only affects its tests. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

variable {p : Point} {G : Fin 3 → germs p} {s : Sheet G}
  {a z b : ℂ} {q u v w : Direction}


open Complex

variable {L : Dual} {n : ℕ} {i j : Fin 3}

def chosen (n : ℕ) (a : ℂ) (G : Fin 3 → germs p) : Submodule ℝ Dual where
  carrier := {L | L ∈ Conic.residual n G ∧ Reads (atlas a G) (transported a (n+1) L)}
  zero_mem' := ⟨(Conic.residual n G).zero_mem,fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro L K ⟨hl,hr⟩ ⟨hk,hu⟩
    refine ⟨(Conic.residual n G).add_mem hl hk,?_⟩
    intro W hw P hp
    change transported a (n+1) L (P • W) + transported a (n+1) K (P • W) = 0
    rw [hr _ hw P hp,hu _ hw P hp,add_zero]
  smul_mem' := by
    rintro r L ⟨hl,hr⟩
    refine ⟨(Conic.residual n G).smul_mem r hl,?_⟩
    intro W hw P hp
    change r • transported a (n+1) L (P • W) = 0
    rw [hr _ hw P hp,smul_zero]

lemma chosen_test (h : L ∈ chosen n a G) :
    Tests (n+1) (reciprocal a (Conic.roots G)) (transported a (n+1) L) ∧
      Reads (atlas a G) (transported a (n+1) L) ∧
      ∃ H : Fin 3 → germs p, Layer n H ∧ pairing (n+1) H = L := by
  obtain ⟨ht,_,hh⟩ := mem_space.mp h.1
  exact ⟨Conic.transport a (fun k _ => principal_degree _ k) ht,h.2,hh⟩

abbrev Coupled (n : ℕ) (a : ℂ) (G : Fin 3 → germs p) := chosen n a G × chosen n a G

def reading (W : Row) : Coupled n a G →ₗ[ℝ] ℂ where
  toFun K := transported a (n+1) K.1.val W + I * transported a (n+1) K.2.val W
  map_add' K H := by simp [transported]; ring
  map_smul' r K := by simp [transported,Complex.real_smul]; ring

def probe (z b : ℂ) (i j : Fin 3) : Coupled n a G →ₗ[ℝ] ℂ × ℂ :=
  (reading (sample z b i)).prod (reading (sample b z j))

lemma coupled_injective (h : Pair (atlas a G) z b i j)
    (ha : Table (reciprocal a (Conic.roots G))) (hn : 12 ≤ n) :
    Function.Injective (probe (n := n) (a := a) (G := G) z b i j) := by
  have hz (K : Coupled n a G) (he : probe z b i j K = 0) : K = 0 := by
    obtain ⟨ht,h₁,U,hu,hU⟩ := chosen_test K.1.property
    obtain ⟨ht',h₂,V,hv,hV⟩ := chosen_test K.2.property
    have hk := h.kills ha (by omega) (atlas_short _ _) (h₁.combine h₂ I) (ht.combine ht' I)
      (congrArg Prod.fst he) (congrArg Prod.snd he)
    change Conic.Kills (n+1) (transported a (n+1) (K.1.val + I • K.2.val)) at hk
    have hc := kills_of_transport hk
    rw [←hU,←hV] at hc
    have he := separate_pair hu hv hc
    exact Prod.ext (Subtype.ext (hU.symm.trans (pairing_vanish (fun i => (he i).1))))
      (Subtype.ext (hV.symm.trans (pairing_vanish (fun i => (he i).2))))
  intro K H he
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,he,sub_self]))

lemma pair_bound (h : Pair (atlas a G) z b i j)
    (ha : Table (reciprocal a (Conic.roots G))) (hn : 12 ≤ n) :
    FiniteDimensional ℝ (chosen n a G) ∧ Module.finrank ℝ (chosen n a G) ≤ 2 := by
  have hi := coupled_injective h ha hn
  let : FiniteDimensional ℝ (Coupled n a G) := FiniteDimensional.of_injective _ hi
  let e : chosen n a G →ₗ[ℝ] Coupled n a G := LinearMap.inl ℝ _ _
  have he : Function.Injective e := fun _ _ hh => congrArg Prod.fst hh
  let : FiniteDimensional ℝ (chosen n a G) := FiniteDimensional.of_injective e he
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  simp [Coupled,Module.finrank_prod] at hb
  exact ⟨inferInstance,by omega⟩

lemma regular_zero (ha : Table (reciprocal a (Conic.roots G))) (hn : 12 ≤ n)
    (h : ∀ z, Regular (atlas a G) z) : chosen n a G = ⊥ := by
  apply eq_bot_iff.mpr
  intro L hL
  obtain ⟨ht,hr,H,hh,rfl⟩ := chosen_test hL
  exact pairing_vanish (raise hh (kills_of_transport
    (family_kills ha (by omega) (atlas_short _ _) hr ht h)))

theorem Valid.bound (hs : Valid s) (ha : (leading (Conic.roots G)).eval a ≠ 0)
    (hn : 12 ≤ n) :
    FiniteDimensional ℝ (chosen n a G) ∧ Module.finrank ℝ (chosen n a G) ≤ 2 ∧
      (OffBalance s → chosen n a G = ⊥) := by
  have hb := reciprocal_table (fun k _ => principal_degree (adj G) k) ha
  have hd : FiniteDimensional ℝ (chosen n a G) ∧ Module.finrank ℝ (chosen n a G) ≤ 2 := by
    rcases hs.sites a with h|⟨_,_,_,_,h⟩
    · rw [regular_zero hb hn h]
      exact ⟨inferInstance,by simp⟩
    exact pair_bound h hb hn
  exact ⟨hd.1,hd.2,fun he => regular_zero hb hn (hs.full he a)⟩

end Heat.Helmholtz.Invertible
