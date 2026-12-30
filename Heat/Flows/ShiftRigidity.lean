module

public import Heat.Flows.ShiftRepeated
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Shift
open Polynomial

variable {K : Type*} [Field K] {d : Derivation ℤ K K} {P Q S : K[X]} {f g : ℕ → K}

variable {D : Fin 3 → Derivation ℤ K K}

variable {ι : Type*} {F : ι → ℕ → K}

/-- Common annihilators of all first spatial derivatives. -/
def ideal (D : Fin 3 → Derivation ℤ K K) (F : ι → ℕ → K) : Ideal K[X] where
  carrier := {P | ∀ a i, act P (diff (D i) (F a)) = 0}
  zero_mem' := fun _ _ => zero_left _
  add_mem' := fun {P Q} hP hQ a i => by rw [add,hP a i,hQ a i,add_zero]
  smul_mem' := fun P {Q} hQ a i => by rw [smul_eq_mul,mul,hQ a i,zero_right]

lemma generator (hp : P ∈ ideal D F) (hn : P ≠ 0) :
    ∃ Q : K[X], Q.Monic ∧ Q.natDegree ≤ P.natDegree ∧
      ∀ R, R ∈ ideal D F ↔ Q ∣ R := by
  classical
  let G := Submodule.IsPrincipal.generator (ideal D F)
  have he (R) : R ∈ ideal D F ↔ G ∣ R := Submodule.IsPrincipal.mem_iff_generator_dvd _
  have hg := (he _).mp hp
  have hz : G ≠ 0 := fun hh => hn (zero_dvd_iff.mp (hh ▸ hg))
  exact ⟨normalize G,monic_normalize hz,natDegree_le_of_dvd (normalize_dvd_iff.mpr hg) hn,
    fun R => (he R).trans normalize_dvd_iff.symm⟩

/-- A family of caloric sequences satisfying a common differential
equation of order at most three has a least such equation whose
coefficients are constant for all three spatial derivations. -/
theorem rigidity [CharZero K] (ha : anisotropic K) (hc : ∀ a, caloric D (F a))
    (hg : ∀ a i, caloric D (diff (D i) (F a))) (h : P ∈ ideal D F)
    (hn : P ≠ 0) (hl : P.natDegree ≤ 3) :
    ∃ Q : K[X], Q.Monic ∧ Q.natDegree ≤ P.natDegree ∧ stationary D Q ∧
      ∀ R, R ∈ ideal D F ↔ Q ∣ R := by
  obtain ⟨Q,hm,hq,he⟩ := generator h hn
  have hv : ∀ a i, act Q (diff (D i) (F a)) = 0 := (he Q).mpr dvd_rfl
  have hh : contact D Q := fun i => (he _).mp fun a j => fourth (hc a) (hv a) i j
  refine ⟨Q,hm,hq,?_,he⟩
  by_contra hz
  obtain ⟨c,hd,n,hn',S,hs,heq⟩ := alternatives hh hm (hq.trans hl) hz
  have hs' : S.Monic := ((monic_X_add_C c).pow n).of_mul_monic_left (heq ▸ hm)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hx : (X + C c)^m * S ∈ ideal D F := by
    intro a i
    rw [mul]
    have h₀ := hv a i
    rw [heq,mul] at h₀
    exact lower ha (fixed_heat (hg a i) hs) hd h₀
  have hle := natDegree_le_of_dvd ((he _).mp hx)
    (mul_ne_zero ((monic_X_add_C c).pow m).ne_zero hs'.ne_zero)
  rw [heq,natDegree_mul ((monic_X_add_C c).pow (m+1)).ne_zero hs'.ne_zero,
    natDegree_mul ((monic_X_add_C c).pow m).ne_zero hs'.ne_zero,
    (monic_X_add_C c).natDegree_pow,(monic_X_add_C c).natDegree_pow,natDegree_X_add_C] at hle
  omega

end Shift
end Heat.Flows
