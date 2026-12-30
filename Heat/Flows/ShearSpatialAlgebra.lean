module

public import Heat.Flows.ShearSpatialNormal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

/-- A rank-one orthogonal germ, with constant radial Laplacian along
the levels, has two alternatives. The radial speed is transnormal or
a fixed nonzero translation descends to the two-dimensional quotient. -/
theorem Space.alternatives [CharZero K] (P : Space K) (hi : Shear.Proportion.FiveSquares K)
    {r s H q c x : K} (ho : P.grad r ⬝ᵥ P.grad s = 0)
    (hr : H^2 * P.speed r = 1) (hs : P.speed s ≠ 0) (ls : P.lap s = q+c*P.speed s)
    (tr : P.fibre r s (P.speed r) = 0) (ts : P.fibre r s (P.speed s) ≠ 0)
    (tp : P.fibre r s (P.lap r) = 0) (tq : P.fibre r s q = 0) (tc : P.fibre r s c = 0)
    (ht : ∀ i : ℕ, P.fibre r s (P.lap^[i] x) = 0)
    (hj : P.determinant r s x (P.lap x) ≠ 0) :
    (∃ t : K, P.grad (P.speed r) = t • P.grad r) ∨
    ∃ v : Vec K, (∀ i j, P.dir i (v j) = 0) ∧ P.walk v r ≠ 0 ∧ P.walk v s ≠ 0 ∧
      ∀ y, P.fibre r s y = 0 → P.fibre r s (P.walk v y) = 0 := by
  let T := P.walk (P.grad r ⨯₃ P.grad s)
  have hf (y : K) : T y = P.fibre r s y := P.walk_apply _ _
  have hv : P.speed r ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hr
    exact zero_ne_one hr
  have to' : P.fibre r s (H^2) = 0 := by
    have he := congrArg T hr
    rw [Derivation.leibniz,hf,hf,tr,smul_zero,zero_add,smul_eq_mul,
      Derivation.map_one_eq_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hv
  have tz : P.fibre r s 0 = 0 := (hf 0).symm.trans (map_zero T)
  let U : Patch K := ⟨P,r,s,H,P.lap r,0,q,c⟩
  have hu : U.Regular := ⟨hr,ho,hs,by simp [U],ls,ts,to',tp,tz,tq,tc⟩
  by_cases he : U.frame.B = 0
  · exact .inl (Patch.axial_gradient hu he)
  have basic (y : K) : U.T y = 0 ↔ P.fibre r s y = 0 := by
    rw [Patch.tangent,mul_eq_zero,or_iff_right (div_ne_zero hu.nzH hu.nz)]
  obtain ⟨v,hv,ha,hb,hp⟩ := Shear.symmetry hu hi he (y := x)
    (fun i => (basic _).mpr (ht i)) (sub_ne_zero.mp (Space.jac hu hj))
  exact .inr ⟨v,hv,ha,hb,fun y hy => (basic _).mp (hp y ((basic _).mpr hy))⟩

end Moving
end Heat.Flows
