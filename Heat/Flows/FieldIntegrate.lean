module

public import Heat.Flows.FieldSeed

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


open Frobenius FiniteHeat
variable {d : P} {l : Form} {u w : Vec} {N : Space} {T S : PolyMatrix} {J K : Segment}


def Independent (n : ℕ) (hn : 2 ≤ n) (z : Data (Coeff n)) :=
  z 1 ⟨0,by omega⟩ * z 2 ⟨1,by omega⟩ - z 2 ⟨0,by omega⟩ * z 1 ⟨1,by omega⟩ ≠ 0

lemma seed_independent (hn : 2 ≤ d.natDegree) (hw : wronskian (slot 1) (slot 2) l ≠ 0) :
    Independent d.natDegree hn (seed l d) := by
  change l ((Polynomial.X ^ 0 : P) • slot 1) * l ((Polynomial.X ^ 1 : P) • slot 2) -
    l ((Polynomial.X ^ 0 : P) • slot 2) * l ((Polynomial.X ^ 1 : P) • slot 1) ≠ 0
  simp only [pow_zero,one_smul,pow_one]
  exact hw

/-- Analytic polynomial constraints on a closed rectangle yield a cyclic
solution on its interior with a nondegenerate jet at the chosen point. -/
theorem OnBox.integrate (h : OnBox T S J K) (hp : p ∈ box J K)
    (hi : RegularPair (spanAt (rowField T S) p) (slot 1) (slot 2))
    (hn : ¬ScalarPair (spanAt (rowField T S) p) (slot 1) (slot 2)) :
    ∃ n ≤ 6, ∃ (c : Coeff n) (hd : 2 ≤ n) (F : Labels → Data (Coeff n)),
      Independent n hd (F p) ∧ ∀ q ∈ box J K,
        Frobenius.Parallel (matrixAt (Cyclic.companion c) T)
          (matrixAt (Cyclic.companion c) S) q F := by
  obtain ⟨d,hd,hle,l,hl,hw⟩ := Frame.select (h.budget hp) hi hn
  have h₀ := degree_lower hd hl hw
  obtain ⟨f,hf,hr,_⟩ := Frobenius.realize
    (fun r hr s hs => constrained (h r hr s hs) (Cyclic.companion (signs d)))
    hp (seed_admissible hd hl)
  exact ⟨d.natDegree,hle,signs d,h₀,f,by rw [hf]; exact seed_independent h₀ hw,hr⟩

end Field
end Spectral
end Heat.Flows
