module

public import Heat.Helmholtz.BasisRank

@[expose] public section

/-! On one ultrafilter-large set every differential polynomial identity of the limiting prime holds simultaneously. -/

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


lemma finite_order {Y : K → Ω → R} (h : ∀ j, ∃ n, X n = Y j) (q : Poly K) :
    ∃ n, applyAt Y q ∈ Low X n := by
  induction q using MvPolynomial.induction_on with
  | C j =>
    rw [applyAt_C]
    exact ⟨0,intCast_mem _ _⟩
  | add A B ih jh =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := jh
    rw [map_add]
    exact ⟨max m n,(Low _ _).add_mem (mono X (le_max_left _ _) hm) (mono X (le_max_right _ _) hn)⟩
  | mul_X A j ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨n,hn⟩ := h j
    rw [map_mul,applyAt_X,←hn]
    exact ⟨max m (n+1),(Low _ _).mul_mem (mono X (le_max_left _ _) hm)
      (coord X (Nat.lt_of_succ_le (le_max_right _ _)))⟩

lemma formula (D : Derivative R) (Y : Ω → K → R) (q : Poly (K × ℕ)) (x : Ω) :
    applyAt (family D Y) q x = applyAt (derivatives D (Y x)) q :=
  map_applyAt (atIndex x) (family D Y) q

theorem transfer [IsDomain R] [CharZero R] [Fintype K]
    (D : Derivative R) (Y : Ω → K → R) (U : Ultrafilter Ω) :
    ∀ᶠ x in U, ∀ q, (∀ᶠ y in U, applyAt (derivatives D (Y y)) q = 0) →
      applyAt (derivatives D (Y x)) q = 0 := by
  obtain ⟨X,d,h,h'⟩ := enumeration D Y
  filter_upwards [h.all U] with x hx q hq
  obtain ⟨m,hm⟩ := finite_order h' q
  rw [←formula]
  exact hx m _ hm (hq.mono fun y hy => (formula _ _ _ _).trans hy)

end ODEBasis

end Heat.Helmholtz.Rational
