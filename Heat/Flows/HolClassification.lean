module

public import Heat.Flows.HolUnique

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}

open FiniteHeat

variable {E : Point → Point → Prop} {T : ℝ → Scalar} {z₀ : Point}


/-- Existence and uniqueness on the entire domain modulo equality of
restrictions. Values assigned off the open image or outside the time
interval have no mathematical significance. -/
def Represented (B : Set Point) (I : Set ℝ) (a b : Scalar) (c u : ℝ)
    (s : ℝ) (z₀ : Point) (T : ℝ → Scalar) (G : ℝ → ℂ → ℂ) : Prop :=
  ComplexHeat (coords '' (pair a b '' B)) I c u G ∧ imagPart (G s) (pair a b z₀) = 0 ∧
    ∀ t ∈ I, ∀ x ∈ B, T t x = (G t (coords (pair a b x))).re

def Classification (B : Set Point) (I : Set ℝ) (E : Point → Point → Prop)
    (a b : Scalar) (c u : ℝ) (s : ℝ) (z₀ : Point) : Prop :=
  ∀ T, (solves B E I T ↔ ∃ G, Represented B I a b c u s z₀ T G) ∧
    ∀ G K, Represented B I a b c u s z₀ T G → Represented B I a b c u s z₀ T K →
      ∀ t ∈ I, EqOn (G t) (K t) (coords '' (pair a b '' B))

theorem classification (hm : Model a b u 0 ![1,0,1] (base c u))
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ x ∈ B, regular a b x)
    (hv : ∀ x ∈ B, globalRank a b B x = 2) (he : Six.Pencil.Fits B a b E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hz : z₀ ∈ B) :
    Classification B I E a b c u s z₀ := by
  intro T
  obtain ⟨hb,hn⟩ := domain hm ho hc hr
  constructor
  · rw [reduction hm ho hc hr hv he hi]
    constructor
    · rintro ⟨F,hf,hF,hT⟩
      obtain ⟨G,hg,h₀,heq⟩ := (profile hm ho hc hr hi hj s (pair a b z₀)).mp ⟨hf,hF⟩
      exact ⟨G,hg,h₀,fun t ht x hx => (hT t ht hx).trans (heq t ht (mem_image_of_mem _ hx))⟩
    rintro ⟨G,hg,_,hT⟩
    exact ⟨_,hg.real_good,(equations hg.real_good).mpr hg.real_heat,fun t ht _ hx => hT _ ht _ hx⟩
  rintro G K ⟨hg,hg₀,hG⟩ ⟨hk,hk₀,hK⟩
  refine unique hb hn hi hj hs (mem_image_of_mem _ hz) hg hk ?_ (hg₀.trans hk₀.symm)
  rintro t ht _ ⟨x,hx,rfl⟩
  exact (hG t ht x hx).symm.trans (hK t ht x hx)

end Hol
end Heat.Flows
