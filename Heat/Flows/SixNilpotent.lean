module

public import Heat.Flows.SixCore

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}

variable {B : Set Point} {a b u : Scalar} {x : Point}

variable {E : Point → Point → Prop} {I : Set ℝ} {t : ℝ} {w : ℝ → Scalar}
open Snapshot


lemma kills (hx : X f = 0) (hy : Y f = 0) : m.evolution f = 0 := by
  simp only [evolution,hx,hy]
  simp [X,Y]

lemma drops_linear (hx : X (X f) = 0) (hz : X (Y f) = 0) (hy : Y (Y f) = 0) :
    X (m.evolution f) = 0 ∧ Y (m.evolution f) = 0 := by
  rw [m.evolution_X,m.evolution_Y,m.kills hx (by rwa [yx]),m.kills hz hy,hx,hy]
  simp

lemma drops_quadratic (hx : X (X (X f)) = 0) (hz : X (X (Y f)) = 0)
    (ht : X (Y (Y f)) = 0) (hy : Y (Y (Y f)) = 0) :
    X (X (m.evolution f)) = 0 ∧ X (Y (m.evolution f)) = 0 ∧ Y (Y (m.evolution f)) = 0 := by
  obtain ⟨h₁,_⟩ := m.drops_linear hx (by rwa [yx]) (by rwa [yx,yx])
  obtain ⟨h₂,h₃⟩ := m.drops_linear hz ht hy
  rw [m.evolution_X,m.evolution_Y]
  simp only [X,Y] at *
  simp only [diff_add,diff_mul,diff_four,h₁,h₂,h₃,hx,ht,hy,mul_zero,zero_mul,add_zero,and_self]

theorem nilpotent (hr : m.regular) (hf : m.allowed f) : m.evolution^[4] f = 0 := by
  obtain ⟨a,b,d,e⟩ := m.degree_drop hr hf
  obtain ⟨g,h,j⟩ := m.drops_quadratic a b d e
  obtain ⟨k,l⟩ := m.drops_linear g h j
  exact m.kills k l

theorem polyharmonic (hr : m.regular) (h : m.Chart B a b) (v : Coeff 6) :
    EqOn (laplacian^[4] (m.poly v ∘ pair a b)) 0 B := by
  let hf := fun y : Point => fun _ : y ∈ B => m.analytic v (pair a b y)
  have ha : ∀ y, ∀ hy : y ∈ B, m.allowed (Bivariate.atPoint (hf y hy)) :=
    fun _ _ => (m.classification hr).mpr ⟨v,(m.germ v).symm⟩
  obtain ⟨hg,he,_,hl⟩ := m.iterate hr h hf ha 4
  intro y hy
  exact (hl hy).trans ((zero_iff (hg y hy)).mp
    ((he y hy).trans (m.nilpotent hr (ha y hy)))).self_of_nhds

end Pencil
end Six
end Heat.Flows
