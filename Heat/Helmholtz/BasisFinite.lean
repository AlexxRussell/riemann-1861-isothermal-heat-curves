module

public import Heat.Helmholtz.BasisBase

@[expose] public section

/-! Hilbert’s basis theorem cuts out the ultrafilter identities on every fixed finite initial segment. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}


lemma finite_identities [Finite K] (Y : K → Ω → R) (U : Ultrafilter Ω) :
    ∀ᶠ x in U, ∀ q, Vanishes U (applyAt Y q) → applyAt Y q x = 0 := by
  obtain ⟨P,hP⟩ : (identities Y U).FG := IsNoetherian.noetherian _
  have h₀ (q : P) : ∀ᶠ x in U, applyAt Y q.val x = 0 := by
    change q.val ∈ identities Y U
    rw [←hP]
    exact Submodule.subset_span q.property
  filter_upwards [eventually_all.mpr h₀] with x hx
  let φ := (Pi.evalRingHom (fun _ : Ω => R) x).comp (applyAt Y)
  have hk : identities Y U ≤ RingHom.ker φ := by
    rw [←hP]
    exact Submodule.span_le.mpr (fun q hq => RingHom.mem_ker.mpr (hx ⟨q,hq⟩))
  intro q hq
  exact RingHom.mem_ker.mp (hk hq)

lemma finite (X : ℕ → Ω → R) (U : Ultrafilter Ω) (n : ℕ) :
    ∀ᶠ x in U, Holds X U n x := by
  filter_upwards [finite_identities (fun i : Fin n => X i.val) U] with x hx
  rintro _ ⟨q,rfl⟩
  exact hx q

end ODEBasis

end Heat.Helmholtz.Rational
