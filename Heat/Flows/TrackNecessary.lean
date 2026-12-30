module

public import Heat.Flows.TrackScalar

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


namespace Jet
variable {B U : Set Point} {a b : Scalar} {x : Point}
    {A H : Labels → Point} {W V : Labels → Labels}



open FiniteHeat Reduced Heat.Helmholtz
variable {E : Point → Point → Prop} {g : Scalar} {I : Set ℝ} {s t : ℝ} {u : ℝ → Scalar}

open Snapshot
variable (h : Patch B U E a b A H W V) (hx : x ∈ U) (ho : IsOpen B)
    (hn : ∀ᶠ q in 𝓝 (pair a b x), H q 2 ≠ 0)
    (hr : Regular (normalized H V) (evolution A W (normalized H V)) (pair a b x))

include h hx ho hn hr

theorem necessary (hi : IsOpen I) (hc : IsPreconnected I)
    (hu : solves B E I u) (hs : Spanning u I x) :
    Separates (normalized H V) (evolution A W (normalized H V)) (pair a b x) := by
  have first (r) (hh : r ∈ I) := tracks h hx ho hn hr (hu.slice ho hi hh)
  constructor
  · obtain ⟨s,hs',t,ht,hts⟩ := spanning_pair hs
    obtain ⟨y,hy,hy₁,_⟩ := first s hs'
    obtain ⟨z,hz,hz₁,_⟩ := first t ht
    unfold records at hy₁ hz₁
    have hd := ((regular_transform hy₁ hz₁).mp hts).1
    intro r s he
    have h₁ := hy.linear hr he
    have h₂ := hz.linear hr he
    obtain ⟨hs'',hr'⟩ := Spectral.eliminate hd (u := -s) (v := r)
      (by linear_combination h₁) (by linear_combination h₂)
    exact ⟨hr',neg_eq_zero.mp hs''⟩
  rintro ⟨c,h₁,h₂⟩
  apply nonscalar ho hi hc (h.sub hx) hu.1 hs c
  intro t ht
  obtain ⟨w,hw,hw₀,hw₁⟩ := first t ht
  obtain ⟨he,hf⟩ := hw.scalar hr h₁ h₂
  unfold records at hw₀ hw₁
  rw [hw₀,hw₁,he,hf,smul_add,smul_smul,smul_smul]

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
