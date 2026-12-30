module

public import Heat.Flows.RadialHeat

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


namespace RadialModes
variable {κ μ ν η α β δ A₀ B₀ : ℝ} {l m n : ℝ → ℝ}

variable {g μ₀ η₀ : ℝ → ℝ}

def Realizes (B : Set Point) (a b : Scalar) (u : ℝ → Scalar) : Prop :=
  ∀ I : Set ℝ, IsOpen I → I.Nonempty → Snapshot.System B I a b u ∧
    ∀ t ∈ I, basicOnFibres a b B (u t)

theorem realizes (h : Orthogonal B a b g μ₀ η₀) (hc : IsPreconnected B)
    (hl : Good (a '' B) univ L) (hm : Good (a '' B) univ M)
    (hv : evolution (a '' B) univ g μ₀ η₀ L M)
    (hs : ∀ (I : Set ℝ), IsOpen I → I.Nonempty → ∀ x ∈ B, active I L M (a x) (b x)) :
    Realizes B a b (profile a b L M) := by
  intro I hi ht
  have hl' : Good (a '' B) I L := ⟨fun _ _ => hl.spatial _ (mem_univ _),
    fun _ _ => hl.joint _ (mem_univ _)⟩
  have hm' : Good (a '' B) I M := ⟨fun _ _ => hm.spatial _ (mem_univ _),
    fun _ _ => hm.joint _ (mem_univ _)⟩
  have hu := (Orthogonal.classification (u := profile a b L M) h hc hi Six.Pencil.Fits.full).mpr
    ⟨L,M,hl',hm',fun r _ => hv r (mem_univ _),fun _ _ _ _ => rfl⟩
  refine ⟨⟨⟨h.dom,fun _ hy => (h.first _ hy).contDiffAt,fun _ hy => (h.second _ hy).contDiffAt,
    h.reg⟩,hc,hi,hu.1,fun t hr => arcs_iff.mp
      (fun y hy z hz e => hu.2 t hr y hy z hz (fibre_includes y hy z hz e)),?_⟩,hu.2⟩
  intro x hx
  exact (spans h.chart hx hl' hm').mpr (hs I hi ht x hx)

end RadialModes
end Transnormal
end Heat.Flows
