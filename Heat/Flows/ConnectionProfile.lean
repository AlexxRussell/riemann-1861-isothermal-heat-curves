module

public import Heat.Flows.ConnectionFollows
public import Heat.Flows.FlatSpatial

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


namespace Connection

open Reduced
variable {M N : Law} {n : ℕ} {Z : FiniteHeat.Coeff n →L[ℝ] FiniteHeat.Coeff n}
    {f : Labels → Data (FiniteHeat.Coeff n)}


lemma step_congr {F G : Labels → ℝ} (he : F =ᶠ[𝓝 p] G) (v : Labels) :
    step v F p = step v G p := by rw [step,step,he.fderiv_eq]

lemma profile (h : ∀ᶠ q in 𝓝 p, Follows M N Z f q) (hr : Regular M N p) (j : Fin n) :
    M.eval (component f 0 j) p + step e₂ (step e₂ (component f 0 j)) p = 0 ∧
      N.eval (component f 0 j) p = Z (f p 0) j := by
  have hx : step e₁ (component f 0 j) =ᶠ[𝓝 p] component f 1 j := h.mono fun _ H => H.first j
  have hy : step e₂ (component f 0 j) =ᶠ[𝓝 p] component f 2 j := h.mono fun _ H => H.second j
  have hw := h.self_of_nhds
  have hxx := (step_congr hx e₁).trans (hw.left 1 j)
  have hxy := (step_congr hy e₁).trans (hw.left 2 j)
  have hyy := (step_congr hy e₂).trans (hw.right 2 j)
  simp only [Law.eval,hxx,hxy,hyy,hx.self_of_nhds,hy.self_of_nhds]
  exact ⟨congrFun (test_transverse M N Z (f p) p) j,
    congrFun (hr.test_spectral Z (f p)) j⟩

def relations (M N : Law) (p : Labels) : Space :=
  spanAt (rowField (hor M N) (ver M N)) p

def Separates (M N : Law) (p : Labels) :=
  RegularPair (relations M N p) (slot 1) (slot 2) ∧
    ¬ScalarPair (relations M N p) (slot 1) (slot 2)

theorem integrate (h : Regular M N p) (hs : Separates M N p) :
    ∃ n ≤ 6, ∃ (c : FiniteHeat.Coeff n) (hd : 2 ≤ n) (F : Labels → Data (FiniteHeat.Coeff n)),
      Independent n hd (F p) ∧ ∀ᶠ q in 𝓝 p, Follows M N (Cyclic.companion c) F q := by
  obtain ⟨J,K,hp,hb⟩ := h.rectangle
  obtain ⟨n,hle,c,hd,F,hi,hf⟩ := hb.integrate hp hs.1 hs.2
  exact ⟨n,hle,c,hd,F,hi,((Frobenius.box_open J K).eventually_mem hp).mono hf⟩


end Connection
end Field
end Spectral
end Heat.Flows
