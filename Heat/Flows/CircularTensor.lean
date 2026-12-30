module

public import Heat.Flows.CircularBasis

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

variable {v : germs p}

/-- Remove the angular dependence using the two adjoint rows. -/
def evenRow (μ : ℝ) (v : germs p) := ev p μ 0 * v - od p μ 0 * X v
def oddRow (μ : ℝ) (v : germs p) := ev p μ 0 * X v - scalar p μ * od p μ 0 * v

lemma reconstruct (μ : ℝ) (v : germs p) :
    v = ev p μ 0 * evenRow μ v + od p μ 0 * oddRow μ v := by
  unfold evenRow oddRow
  linear_combination -v * wronskian p μ 0

lemma row_X (hx : X (X v) = scalar p μ * v) :
    X (evenRow μ v) = 0 ∧ X (oddRow μ v) = 0 := by
  unfold X at *
  constructor <;> simp [evenRow,oddRow,X,hx] <;> ring

lemma row_Y (hy : Y (Y v) = scalar p ν * v) (μ : ℝ) :
    Y (Y (evenRow μ v)) = scalar p ν * evenRow μ v ∧
    Y (Y (oddRow μ v)) = scalar p ν * oddRow μ v := by
  have he : Y (Y (X v)) = scalar p ν * X v := by rw [yx,yx,hy]; simp [X]
  unfold Y X at he
  unfold Y at hy ⊢
  constructor <;> simp [evenRow,oddRow,X,hy,he] <;> ring

lemma univariate (hx : X v = 0) (hy : Y (Y v) = scalar p ν * v) :
    ∃ a b : ℝ, v = scalar p a * ev p ν 1 + scalar p b * od p ν 1 := by
  have hh : X (Y v) = 0 := by rw [← yx,hx]; simp
  unfold X at hx hh
  unfold Y at hy hh
  obtain ⟨a,ha⟩ := Bivariate.constant (ev p ν 1 * v - od p ν 1 * Y v)
    (by simp [X,Y,hx,hh]) (by simp [Y,hy];ring)
  obtain ⟨b,hb⟩ := Bivariate.constant (ev p ν 1 * Y v - scalar p ν * od p ν 1 * v)
    (by simp [X,Y,hx,hh]) (by simp [Y,hy];ring)
  refine ⟨a,b,?_⟩
  rw [← ha,← hb]
  linear_combination -v * wronskian p ν 1

theorem tensor (hx : X (X v) = scalar p μ * v) (hy : Y (Y v) = scalar p ν * v) :
    ∃ a b c d : ℝ, v =
      ev p μ 0 * (scalar p a * ev p ν 1 + scalar p b * od p ν 1) +
      od p μ 0 * (scalar p c * ev p ν 1 + scalar p d * od p ν 1) := by
  obtain ⟨ha,hb⟩ := row_X hx
  obtain ⟨hc,hd⟩ := row_Y hy μ
  obtain ⟨a,b,he⟩ := univariate ha hc
  obtain ⟨c,d,hf⟩ := univariate hb hd
  exact ⟨a,b,c,d,by rw [← he,← hf,← reconstruct]⟩

end Circular
end Transnormal
end Heat.Flows
