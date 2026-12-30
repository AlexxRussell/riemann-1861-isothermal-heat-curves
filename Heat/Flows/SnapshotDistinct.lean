module

public import Heat.Flows.SnapshotAlternative

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}

open FiniteHeat Reduced
variable {T : Set Point}


/-- A nonproportional symbol somewhere on the connected arc.
No derivative is taken at the mark. -/
def Distinct (a b : Scalar) (B : Set Point) (p : Point) :=
  ∃ y ∈ arc a b B p, ¬ ∃ k : ℝ, gram a b y = k • gram a b p

lemma Chart.distinct_change (h : Chart B a b)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ B, ContDiffAt ℝ 2 g y)
    (hF : basicOnArcs a b B f) (hG : basicOnArcs a b B g)
    (hp : p ∈ B) (hr : regular f g p) :
    Distinct a b B p ↔ Distinct f g B p := by
  obtain ⟨r,s,h₁⟩ := h.gradient_arc hf hF hp
  obtain ⟨t,v,h₂⟩ := h.gradient_arc hg hG hp
  have hx := mem_arc a b hp
  have hn := ((regular_transform (h₁ _ hx) (h₂ _ hx)).mp hr).1
  have he := (h.change hf hg hF hG hp hr).1
  unfold Distinct
  rw [← he]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  apply not_congr
  apply exists_congr
  intro k
  rw [gram_transform (h₁ _ hy) (h₂ _ hy),gram_transform (h₁ _ hx) (h₂ _ hx),← map_smul]
  exact (gramAction_inj hn).eq_iff.symm

lemma Local.direction (l : Local B U a b f g A H W p) (hr : arcRank f g B p = 2) :
    Distinct f g B p ↔ ¬ ∃ k : ℝ, gram f g p = k • H (pair f g p) := by
  have hp := l.sub l.mark
  obtain ⟨z,hz,he⟩ := l.secant
  have hn := l.pencil.ne _ l.mark
  have h₀ : gram f g p ≠ 0 :=
    fun h => (Fiber.gram_pos (l.pencil.chart.reg _ l.mark)).ne' (congrFun h 0)
  rw [he] at hn ⊢
  constructor
  · rintro ⟨y,hy,hy'⟩ ⟨k,hk⟩
    have hk' : k ≠ 0 := by intro h;rw [h,zero_smul] at hk;exact h₀ hk
    have hc := ((rank_two_test (mem_arc f g hp)).mp hr).2
    obtain ⟨r,hr⟩ := parallel (hc z hz y hy) hn
    have ht := (inv_smul_eq_iff₀ hk').mpr hk
    exact hy' ⟨r*k⁻¹+1,by rw [add_smul,one_smul,mul_smul,ht,← hr];abel⟩
  intro hv
  refine ⟨z,hz,?_⟩
  rintro ⟨k,hk⟩
  have ht : k-1 ≠ 0 := sub_ne_zero.mpr (by intro h;rw [h,one_smul] at hk;exact hn (sub_eq_zero.mpr hk))
  apply hv
  refine ⟨(k-1)⁻¹,?_⟩
  have he' : gram f g z - gram f g p = (k-1) • gram f g p := by rw [hk,sub_smul,one_smul]
  rw [he',inv_smul_smul₀ ht]

end Snapshot
end Heat.Flows
