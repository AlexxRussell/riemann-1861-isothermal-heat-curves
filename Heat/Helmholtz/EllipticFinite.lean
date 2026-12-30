module

public import Heat.Helmholtz.EllipticSelect

@[expose] public section

/-! Global uniqueness from the finite record outside the two persistent geometric families. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

open Singular (det)
variable {p : Point} {H K : Model p} {ζ : ℂ} {r s : germs p} {M : Recovery.Law}

open Recovery (Cover ChartType)
variable {μ ν σ : ℝ} {a b c d e f : Scalar} {S : Set Point} {k : ChartType}

def Determined (S : Set Point) (H : Cover k a b c μ ν σ p) :=
  ∀ d e f, Triple S d e f μ ν σ → ∀ K : Cover k d e f μ ν σ p, Ordinary K.model →
    K.data = H.data → EqOn d a S ∧ EqOn e b S ∧ EqOn f c S

theorem alternatives (ho : IsOpen S) (hc : IsPreconnected S) (hp : p ∈ S)
    (ht : Triple S a b c μ ν σ) (H : Cover k a b c μ ν σ p) (hr : Ordinary H.model) :
    (Singular.singular H.model ∧ Singular.Profiles (Line.input ho hp ht) μ ν σ) ∨
    (0 < evaluate p (det H.model) ∧ ExactField H.model) ∨ Determined S H := by
  rcases Roots.alternatives ho hc hp ht H hr.1 with hf|⟨hd,he⟩|hu
  · exact .inl hf
  · right
    by_cases hn : ExactField H.model
    · exact .inl ⟨hd,hn⟩
    right
    intro d e f ht' K hk hd'
    exact Recovery.global_of_raises ht ht' ho hc hp H K
      (raises hr.2 hk.2 H.system K.system (congrArg Prod.fst hd') he hn) hd'
  exact .inr (.inr fun d e f h K hk => hu d e f h K hk.1)

end Heat.Helmholtz.Elliptic
