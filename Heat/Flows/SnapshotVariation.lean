module

public import Heat.Flows.SnapshotLocal
public import Heat.Helmholtz.GramVariation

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


namespace Pencil

variable (h : Pencil B a b A H W)

include h

lemma regular_arc (hp : p ∈ B) : RegularArc a b B p :=
  ⟨h.chart.dom,hp,h.chart.first,h.chart.second,fun _ hy => h.chart.reg _ (on_arc hy).1⟩

lemma rank_two (hp : p ∈ B) : arcRank a b B p = 2 :=
  h.chart.varies _ Subset.rfl h.chart.dom _ hp

lemma tangent (hp : p ∈ B) : ∃ r : ℝ, first a b p = r • H (pair a b p) := by
  have hr := h.rank_two hp
  have hx := mem_arc a b hp
  obtain ⟨y,hy,hne⟩ := ((rank_two_test hx).mp hr).1
  obtain ⟨t,ht⟩ := first_parallel (h.regular_arc hp) hr hx hy hne
  obtain ⟨r,h₁,_⟩ := h.chart.image p hp
  obtain ⟨s,h₂,_⟩ := h.chart.image y (on_arc hy).1
  rw [pair_eq_iff.mpr (on_arc hy).2] at h₂
  refine ⟨t*(s-r),?_⟩
  rw [← ht,h₁,h₂,mul_smul,sub_smul]
  congr 1
  abel

lemma varies (hp : p ∈ B) (hn : Fiber.variation a b p ≠ 0) :
    ¬ ∃ k : ℝ, gram a b p = k • H (pair a b p) := by
  rintro ⟨k,hg⟩
  obtain ⟨r,hr⟩ := h.tangent hp
  apply hn
  rw [Fiber.variation,hr,hg]
  simp

lemma proportional (hp : p ∈ B) (hn : first a b p ≠ 0)
    (hv : Fiber.variation a b p = 0) : ∃ k : ℝ, gram a b p = k • H (pair a b p) := by
  obtain ⟨r,hr⟩ := h.tangent hp
  have he : first a b p ⨯₃ gram a b p = 0 := by
    rw [← cross_anticomm,show gram a b p ⨯₃ first a b p = 0 from hv,neg_zero]
  obtain ⟨k,hk⟩ := parallel he hn
  exact ⟨k*r,by rw [hk,hr,mul_smul]⟩

lemma drift_eq (hp : p ∈ B) : Heat.Flows.drift a b p = W (pair a b p) := by
  obtain ⟨r,_,he⟩ := h.chart.image p hp
  simpa only [Pi.zero_apply,smul_zero,add_zero] using he

lemma drift_z (hp : p ∈ B) : Z a b (laplacian a) p = 0 ∧ Z a b (laplacian b) p = 0 := by
  have hc (y) (hy : y ∈ arc a b B p) : laplacian a y = laplacian a p ∧
      laplacian b y = laplacian b p := by
    apply pair_eq_iff.mp
    rw [← show Heat.Flows.drift a b y = pair (laplacian a) (laplacian b) y from rfl,h.drift_eq (on_arc hy).1,
      pair_eq_iff.mpr (on_arc hy).2,← h.drift_eq hp]
    rfl
  have ha := h.chart.first p hp
  have hb := h.chart.second p hp
  exact ⟨Z_of_arc_constant h.chart.dom hp ha hb (Fiber.anaLap ha) fun _ hy => (hc _ hy).1,
    Z_of_arc_constant h.chart.dom hp ha hb (Fiber.anaLap hb) fun _ hy => (hc _ hy).2⟩

end Pencil

end Snapshot
end Heat.Flows
