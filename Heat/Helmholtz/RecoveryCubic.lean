module

public import Heat.Helmholtz.RecoveryTop

@[expose] public section

/-! The two coprime binary symbols recover every coefficient from degree three onward, in any quotient. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

variable {F G K L : Rows p}


lemma cubic_block (h : IsUnit (c^2-4*c*d*v+4*d^2*u))
    (hc : Coeff I (n+1) (contract c d 0 F)) (hd : Coeff I (n+1) (contract u v 1 F))
    (i j : ℕ) (he : i+j ≤ n) :
    F (i+3) j ∈ I ∧ F (i+2) (j+1) ∈ I ∧ F (i+1) (j+2) ∈ I ∧ F i (j+3) ∈ I := by
  have hu : IsUnit ((modI I c)^2 - 4*modI I c*modI I d*modI I v +
      4*(modI I d)^2*modI I u) := by
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat] using h.map (modI I)
  have h₁ := zero_of_mem (hc (i+1) j (by omega))
  have h₂ := zero_of_mem (hc i (j+1) (by omega))
  have h₃ := zero_of_mem (hd (i+1) j (by omega))
  have h₄ := zero_of_mem (hd i (j+1) (by omega))
  simp only [contract_at,map_add,map_mul,map_ofNat,zero_mul,one_mul,add_zero]
    at h₁ h₂ h₃ h₄
  obtain ⟨hx,hy,hz,hw⟩ := Fiber.Order.cubic hu h₁ h₂ h₃ h₄
  exact ⟨mem_of_zero hx,mem_of_zero hy,mem_of_zero hz,mem_of_zero hw⟩

lemma cubic (h : IsUnit (c^2-4*c*d*v+4*d^2*u)) (hf : Coeff I 2 F)
    (hc : Coeff I (n+1) (contract c d 0 F)) (hd : Coeff I (n+1) (contract u v 1 F)) :
    Coeff I (n+3) F := by
  intro i j hij
  rcases i with _|(_|(_|i))
  · rcases j with _|(_|(_|j))
    · exact hf _ _ (by omega)
    · exact hf _ _ (by omega)
    · exact hf _ _ (by omega)
    exact (cubic_block h hc hd 0 j (by omega)).2.2.2
  · rcases j with _|(_|j)
    · exact hf _ _ (by omega)
    · exact hf _ _ (by omega)
    exact (cubic_block h hc hd 0 j (by omega)).2.2.1
  · cases j with
    | zero => exact hf _ _ (by omega)
    | succ j => exact (cubic_block h hc hd 0 j (by omega)).2.1
  exact (cubic_block h hc hd i j (by omega)).1

end Heat.Helmholtz.Recovery
