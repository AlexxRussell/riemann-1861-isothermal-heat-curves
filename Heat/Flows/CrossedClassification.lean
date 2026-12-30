module

public import Heat.Flows.CrossedRigidity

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


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

abbrev Chart (B : Set Point) (a b : Scalar) := LineChart B a b metric vertical driftField 0
abbrev lifted (a b : Scalar) (L : ℝ → ℝ → ℝ) (d : ℝ) :=
  profile a b L (fun _ _ => d)

def Solutions (B : Set Point) (I : Set ℝ) (a b : Scalar) (u : ℝ → Scalar) :=
  ∃ L d, Good (a '' B) I L ∧ radialHeat (a '' B) I L ∧ Snapshot.Agrees B I u (lifted a b L d)

theorem classification (h : Chart B a b) (hc : IsConnected B) (ha : ∀ x ∈ B, 0 < a x)
    (hi : IsOpen I) (hj : IsConnected I) (he : Six.Pencil.Fits B a b E) :
    solves B E I u ↔ Solutions B I a b u := by
  rw [Transnormal.classification h hc.isPreconnected hi he]
  obtain ⟨ho,hc'⟩ := Transnormal.image h hc.isPreconnected
  have hs : IsConnected (pair a b '' B) := ⟨hc.nonempty.image _,hc'⟩
  have hp : ∀ s ∈ proj 0 (pair a b '' B), 0 < s := by
    rw [fst_image]
    rintro _ ⟨x,hx,rfl⟩
    exact ha _ hx
  rw [Solutions,← fst_image a b]
  constructor
  · rintro ⟨L,M,hl,hm,hh,hq⟩
    obtain ⟨hu,d,hd⟩ := rigidity ho hs hi hj hl hm hh hp
    refine ⟨L,d,hl,hu,fun t ht x hx => (hq t ht hx).trans ?_⟩
    have hr : a x ∈ proj 0 (pair a b '' B) := mem_proj 0 (mem_image_of_mem _ hx)
    simp only [lifted,profile,hd t ht _ hr]
  rintro ⟨L,d,hl,hu,hq⟩
  exact ⟨L,fun _ _ => d,hl,Good.static (fun _ _ => analyticAt_const),law_const hl hu d,hq⟩

theorem spans (h : Chart B a b) (hx : x ∈ B) (hl : Good (a '' B) I L) (d : ℝ) :
    Spanning (lifted a b L d) I x ↔ d ≠ 0 ∧
      ∃ t ∈ I, ∃ v ∈ I, deriv (L t) (a x) ≠ deriv (L v) (a x) := by
  have hm : Good (a '' B) I (fun _ _ => d) := Good.static (fun _ _ => analyticAt_const)
  rw [Transnormal.spans h hx hl hm,active]
  have he (s t : ℝ) :
      row L (fun _ _ => d) s (a x) (b x) * d - d * row L (fun _ _ => d) t (a x) (b x) =
        d * (deriv (L s) (a x) - deriv (L t) (a x)) := by
    simp [row]
    ring
  simp only [he,ne_eq,mul_eq_zero,sub_eq_zero,not_or]
  constructor
  · rintro ⟨s,hs,t,ht,h₀,h₁⟩
    exact ⟨h₀,s,hs,t,ht,h₁⟩
  rintro ⟨h₀,s,hs,t,ht,h₁⟩
  exact ⟨s,hs,t,ht,h₀,h₁⟩

end Crossed
end Transnormal
end Heat.Flows
