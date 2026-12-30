module

public import Heat.Flows.TransClassification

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


def row (L M : ℝ → ℝ → ℝ) (t s h : ℝ) :=
  deriv (L t) s + h * deriv (M t) s

def active (I : Set ℝ) (L M : ℝ → ℝ → ℝ) (s h : ℝ) :=
  ∃ t ∈ I, ∃ v ∈ I, row L M t s h * M v s - M t s * row L M v s h ≠ 0

theorem spans (h : LineChart B a b A vertical W 0) (hx : x ∈ B)
    (hl : Good (a '' B) I L) (hm : Good (a '' B) I M) :
    Spanning (profile a b L M) I x ↔ active I L M (a x) (b x) := by
  have ch : Snapshot.Chart B a b := ⟨h.dom,fun _ hy => (h.first _ hy).contDiffAt,
    fun _ hy => (h.second _ hy).contDiffAt,h.reg⟩
  have hv (r) (hr : r ∈ I) : basicOnArcs a b B (profile a b L M r) := by
    apply arcs_iff.mp
    exact fun y hy z hz e => congrArg (affine L M r) (fibre_includes y hy z hz e)
  have hg (r) (hr : r ∈ I) : gradient (profile a b L M r) x =
      row L M r (a x) (b x) • gradient a x + M r (a x) • gradient b x :=
    value_gradient (h.first _ hx) (h.second _ hx) (hl.spatial _ hr _ (mem_image_of_mem _ hx))
      (hm.spatial _ hr _ (mem_image_of_mem _ hx)) Filter.EventuallyEq.rfl
  rw [ch.spanning_iff hx (fun _ ht _ hy => ((good h hl hm).spatial _ ht _ hy).contDiffAt) hv]
  constructor
  · rintro ⟨r,hr,s,hs,hh⟩
    exact ⟨r,hr,s,hs,((regular_transform (hg r hr) (hg s hs)).mp hh).1⟩
  rintro ⟨r,hr,s,hs,hh⟩
  exact ⟨r,hr,s,hs,(regular_transform (hg r hr) (hg s hs)).mpr ⟨hh,h.reg _ hx⟩⟩

end Transnormal
end Heat.Flows
