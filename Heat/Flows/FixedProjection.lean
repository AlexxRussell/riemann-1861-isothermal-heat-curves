module

public import Heat.Flows.FixedObstruction
public import Heat.Flows.SnapshotWhole

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

def projection (a b : Scalar) (p d : Point) : Labels :=
  ![gradient a p ⬝ᵥ d, gradient b p ⬝ᵥ d]

lemma direction_iff : direction a b p d ↔ projection a b p d ≠ 0 := by
  classical
  simp only [direction,ne_eq,←not_and_or,funext_iff,Fin.forall_fin_two,
    projection,Matrix.cons_val,Pi.zero_apply]

lemma onto (h : regular a b p) : Function.Surjective (projection a b p) := by
  intro y
  obtain ⟨d,e,hd,hd',he',he⟩ := dual_pair h
  refine ⟨(y 0/(gradient a p ⬝ᵥ d)) • d + (y 1/(gradient b p ⬝ᵥ e)) • e,?_⟩
  funext i
  fin_cases i <;> simp only [projection,dotProduct_add,dotProduct_smul,
    hd',he',smul_eq_mul,mul_zero,add_zero,zero_add,div_mul_cancel₀ _ hd,div_mul_cancel₀ _ he] <;> rfl

/-- Proportional projected directions on different sheets give
proportional signals for every whole-fibre solution. -/
theorem transport (h : Chart B a b) (hp : p ∈ B) {q e : Point} (hq : q ∈ fibre a b B p)
    {r : ℝ} (hr : projection a b q e = r • projection a b p d)
    (hu : solves B (fibres a b) I u) : signal u I q e = r • signal u I p d := by
  funext t
  obtain ⟨v,w,he⟩ := h.fibre_gradient (fun _ hx => (hu.1.heat _ t.property _ hx).1)
    (hu.2 _ t.property) p
  have h₁ : gradient a q ⬝ᵥ e = r * (gradient a p ⬝ᵥ d) := congrFun hr 0
  have h₂ : gradient b q ⬝ᵥ e = r * (gradient b p ⬝ᵥ d) := congrFun hr 1
  simp only [signal,value,Pi.smul_apply,smul_eq_mul,he q hq,he p (self_mem_fibre hp _ _),
    add_dotProduct,smul_dotProduct,h₁,h₂]
  ring

theorem projective (h : Chart B a b) (hp : p ∈ B) {q e : Point} (hq : q ∈ fibre a b B p)
    {r : ℝ} (hn : r ≠ 0) (hr : projection a b q e = r • projection a b p d) :
    traces B (fibres a b) I q e = traces B (fibres a b) I p d := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [transport h hp hq hr hu]
    exact Submodule.smul_mem _ _ (trace_mem hu p d)
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  have hm := trace_mem hu q e
  rw [transport h hp hq hr hu] at hm
  have h' := Submodule.smul_mem _ r⁻¹ hm
  rw [inv_smul_smul₀ hn] at h'
  exact h'


lemma has_signal (hn : traces B E I p d ≠ ⊥) :
    ∃ u, solves B E I u ∧ ∃ t ∈ I, value u p d t ≠ 0 := by
  by_contra! he
  apply hn
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  change signal u I p d ∈ (⊥ : Submodule ℝ (I → ℝ))
  rw [Submodule.mem_bot]
  exact funext fun t => he u hu t t.property

/-- In the absence of a rank-zero direction there are two independent
snapshot gradients. The snapshots may belong to different solutions. -/
theorem local_pair (h : Chart B a b) (hp : p ∈ B)
    (hz : ∀ d, ¬ Z₀ B E I a b p d) :
    ∃ u v, solves B E I u ∧ solves B E I v ∧ ∃ t ∈ I, ∃ s ∈ I, regular (u t) (v s) p := by
  obtain ⟨d,_,hd,_,_,_⟩ := dual_pair (h.reg _ hp)
  obtain ⟨u,hu,t,ht,hn⟩ := has_signal (fun he => hz d ⟨Or.inl hd,he⟩)
  have hv : gradient (u t) p ≠ 0 := fun he => hn (by rw [value,he,zero_dotProduct])
  obtain ⟨e,he,he'⟩ := annihilator (h.reg _ hp) hv
  obtain ⟨v,hw,s,hs,hm⟩ := has_signal (fun hh => hz e ⟨he,hh⟩)
  refine ⟨u,v,hu,hw,t,ht,s,hs,fun hh => ?_⟩
  obtain ⟨r,hr⟩ := parallel hh hv
  exact hm (by rw [value,hr,smul_dotProduct,he',smul_zero])

end Fixed
end Heat.Flows
