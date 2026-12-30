module

public import Heat.Flows.ShearGaugePatch

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

def invariant (r s : Scalar) (F G : ℝ → ℝ) : Scalar := fun x => G (s x) - F (r x)

lemma difference (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    gradient (fun y => f y - g y) x = gradient f x - gradient g x := by
  funext i
  rw [Pi.sub_apply,← Null.D_axis hf,← Null.D_axis hg,← D_sub _ hf hg]
  exact (Null.D_axis (hf.sub hg) i).symm

variable (h : Directed B r s A W V a b)
    (H : Clock a F (r '' B)) (L : Clock b G (s '' B))
include h H L


lemma analytic (hx : x ∈ B) : AnalyticAt ℝ (invariant r s F G) x :=
  (L.comp hx (h.second _ hx)).sub (H.comp hx (h.first _ hx))

lemma gradient_invariant (hx : x ∈ B) :
    gradient (invariant r s F G) x = gradient (G ∘ s) x - gradient (F ∘ r) x :=
  difference (L.comp hx (h.second _ hx)) (H.comp hx (h.first _ hx))

lemma fixed (hx : x ∈ B) : gradient (invariant r s F G) x 2 = 0 := by
  rw [h.gradient_invariant H L hx,Pi.sub_apply,
    L.axis hx (h.second _ hx) (h.second_velocity _ hx),
    H.axis hx (h.first _ hx) (h.first_velocity _ hx),sub_self]

end Directed
end Spatial
end Moving
end Heat.Flows
