module

public import Heat.Helmholtz.SingularAtlas

@[expose] public section

/-! At an ordinary singular seed the triple is either a plane or sphere family or is determined globally by the finite jet record. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

open Recovery (Cover ChartType)

variable {p : Point} {μ ν σ κ r s : ℝ} {a b c d e f : Scalar} {B : Set Point}
  {k : ChartType} {X Y : Model p} {M : Law}

def Determined (B : Set Point) (H : Cover k a b c μ ν σ p) :=
  ∀ d e f, Triple B d e f μ ν σ → ∀ K : Cover k d e f μ ν σ p, Ordinary K.model →
    K.data = H.data → EqOn d a B ∧ EqOn e b B ∧ EqOn f c B

theorem alternatives (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (ht : Triple B a b c μ ν σ) (H : Cover k a b c μ ν σ p) (hr : Ordinary H.model)
    (hd : evaluate p (det H.model) = 0) :
    singular H.model ∧ (Family (Line.input ho hp ht) μ ν σ ∨ Determined B H) := by
  have hx : singular H.model := sub_eq_zero.mp (hr.rank.resolve_right (not_not.mpr hd))
  refine ⟨hx,?_⟩
  by_cases he : exceptional H.model
  · exact Or.inl (family ho hp ht H hx (hr.secondary he))
  right
  intro d e f ht' K hk hd'
  exact finite ho hc hp ht ht' H K hx (hr.primary_pair hk (congrArg Prod.fst hd')) he hd'

end Heat.Helmholtz.Singular
