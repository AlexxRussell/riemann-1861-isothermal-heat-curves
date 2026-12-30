module

public import Heat.Helmholtz.ConicSpace

@[expose] public section

/-! A simple pair leaves at most two real homogeneous coordinates at order thirteen and above. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Complex

variable {p : Point} {n : ℕ} {R : ℕ → Row} {S : Set Row} {z w : ℂ} {i j : Fin 3}

abbrev Joint (p : Point) (n : ℕ) (R : ℕ → Row) (S : Set Row) :=
  space p n R S × space p n R S

def reading (W : Row) : Joint p n R S →ₗ[ℝ] ℂ where
  toFun K := K.1.val W + I * K.2.val W
  map_add' K H := by simp; ring
  map_smul' r K := by simp [Complex.real_smul]; ring

def probe (z w : ℂ) (i j : Fin 3) : Joint p n R S →ₗ[ℝ] ℂ × ℂ :=
  (reading (sample z w i)).prod (reading (sample w z j))

theorem Pair.injective (h : Pair S z w i j) (hr : Table R) (hd : 12 ≤ n) (hs : Short S) :
    Function.Injective (probe (p := p) (n := n) (R := R) (S := S) z w i j) := by
  have hz (K : Joint p n R S) (he : probe z w i j K = 0) : K = 0 := by
    obtain ⟨ht,h₁,H,hh,hH⟩ := mem_space.mp K.1.property
    obtain ⟨ht',h₂,G,hg,hG⟩ := mem_space.mp K.2.property
    have hk := h.kills hr (by omega) hs (h₁.combine h₂ I) (ht.combine ht' I)
      (congrArg Prod.fst he) (congrArg Prod.snd he)
    rw [← hH,← hG] at hk
    have hv := separate_pair hh hg hk
    exact Prod.ext (Subtype.ext (hH.symm.trans (pairing_vanish (fun i => (hv i).1))))
      (Subtype.ext (hG.symm.trans (pairing_vanish (fun i => (hv i).2))))
  intro K H he
  exact sub_eq_zero.mp (hz _ (by rw [map_sub,he,sub_self]))

theorem Pair.dimension (h : Pair S z w i j) (hr : Table R) (hd : 12 ≤ n) (hs : Short S) :
    FiniteDimensional ℝ (space p n R S) ∧ Module.finrank ℝ (space p n R S) ≤ 2 := by
  have hi := h.injective (p := p) hr hd hs
  let : FiniteDimensional ℝ (Joint p n R S) := FiniteDimensional.of_injective _ hi
  let e : space p n R S →ₗ[ℝ] Joint p n R S := LinearMap.inl ℝ _ _
  have he : Function.Injective e := fun _ _ hh => congrArg Prod.fst hh
  let : FiniteDimensional ℝ (space p n R S) := FiniteDimensional.of_injective e he
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  simp [Joint,Module.finrank_prod] at hb
  exact ⟨inferInstance,by omega⟩

end Heat.Helmholtz.Conic
