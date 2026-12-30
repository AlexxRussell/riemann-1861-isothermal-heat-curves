module

public import Heat.Flows.FieldCoeff

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

variable {F H : Family} {G J : Poly p} {t : ℝ}


lemma Presented.zero_coeff {n : ℕ} (h : Presented p F G)
    (hz : ∀ᶠ q in 𝓝 p, (F q).coeff n = 0) : G.coeff n = 0 := by
  apply Subtype.ext
  rw [h.coeff]
  exact Germ.coe_eq.mpr (show (fun q => (F q).coeff n) =ᶠ[𝓝 p] (fun _ => 0) from hz)

lemma Presented.high {j n : ℕ} (h : Presented p F G) (v : Labels)
    (hh : ∀ᶠ q in 𝓝 p, ∃ a, High (F q) j n a) :
    High (dir v F p) j (n+1) 0 := by
  by_cases hz : dir v F p = 0
  · rw [hz]
    exact High.zero _ _
  suffices he : 2*(dir v F p).natDegree+j ≤ n by
    exact Top.raise (a := (pad j (dir v F p)).coeff n)
      ⟨by rw [pad_degree j hz];exact he,rfl⟩ (Nat.lt_succ_self _)
  by_contra! hn
  let k := (dir v F p).natDegree
  have hk : G.coeff k = 0 := by
    apply h.zero_coeff
    filter_upwards [hh] with q ⟨a,ha⟩
    by_cases hf : F q = 0
    · simp [hf]
    have := ha.bound hf
    exact coeff_eq_zero_of_natDegree_lt (by unfold k;omega)
  apply (leadingCoeff_ne_zero.mpr hz)
  change (dir v F p).coeff k = 0
  rw [← h.mark_dir]
  change ((D v G).map (evaluate p)).coeff k = 0
  rw [coeff_map,D_coeff,hk,diff_zero,map_zero]

end Field
end Spectral
end Heat.Flows
