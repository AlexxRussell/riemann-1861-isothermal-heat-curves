module

public import Heat.Helmholtz.BasisTransfer

@[expose] public section

/-! A finite subfamily defines the common solutions of arbitrary ordinary differential polynomial equations over an integral domain of characteristic zero. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}

variable {D : Derivative R}


theorem finite_basis [IsDomain R] [CharZero R] [Fintype K] (D : Derivative R)
    (S : Set (Poly (K × ℕ))) :
    ∃ P : Finset S, ∀ y : K → R, (∀ q ∈ P, applyAt (derivatives D y) q.val = 0) ↔
      ∀ q ∈ S, applyAt (derivatives D y) q = 0 := by
  classical
  suffices ∃ P : Finset S, ∀ y : K → R, (∀ q ∈ P, applyAt (derivatives D y) q.val = 0) →
      ∀ q ∈ S, applyAt (derivatives D y) q = 0 by
    obtain ⟨P,hP⟩ := this
    exact ⟨P,fun y => ⟨hP y,fun h q _ => h _ q.property⟩⟩
  by_contra! he
  choose Y hY q hq hf using he
  let U := Ultrafilter.of (atTop : Filter (Finset S))
  have hz (P : Poly (K × ℕ)) (hp : P ∈ S) : ∀ᶠ i in U, applyAt (derivatives D (Y i)) P = 0 := by
    let j : S := ⟨P,hp⟩
    have hi : ∀ᶠ i in U, ({j} : Finset S) ⊆ i :=
      (eventually_ge_atTop ({j} : Finset S)).filter_mono (Ultrafilter.of_le _)
    exact hi.mono fun i h => hY i j (h (Finset.mem_singleton_self _))
  obtain ⟨i,hi⟩ := (transfer D Y U).exists
  exact hf i (hi _ (hz _ (hq i)))

end ODEBasis

end Heat.Helmholtz.Rational
