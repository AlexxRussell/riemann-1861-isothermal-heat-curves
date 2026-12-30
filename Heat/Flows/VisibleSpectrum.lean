module

public import Heat.Flows.EqualTranslation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

lemma stable_eigen (ho : IsOpen B) (hf : EigenOn B f μ) (he : descends B E f) :
    stable B E f := by
  have ha := Reg.eigen_analytic ho hf
  have hi (n : ℕ) : EqOn (laplacian^[n] f) (fun z => μ^n*f z) B := by
    induction n with
    | zero => intro z _; simp
    | succ n ih =>
      intro z hz
      rw [Function.iterate_succ_apply',lap_congr (ih.eventuallyEq_of_mem (ho.mem_nhds hz))]
      have hl := lap_affine (ha z hz).contDiffAt (ha z hz).contDiffAt (μ^n) 0 0
      simp only [zero_mul,add_zero,hf.2 z hz] at hl
      simp only [hl,pow_succ,mul_assoc]
  intro n
  refine ⟨fun z hz => (anaMul analyticAt_const (ha z hz)).congr
    (hi n |>.eventuallyEq_of_mem (ho.mem_nhds hz)).symm,?_⟩
  intro z hz w hw he'
  simp only [hi n hz,hi n hw,he _ hz _ hw he']

def eigen (ho : IsOpen B) (hf : EigenOn B f μ) (he : descends B E f) : core ho E :=
  ⟨view B f,(mem_core ho).mpr (stable_eigen ho hf he)⟩

lemma eigen_value (ho : IsOpen B) (hf : EigenOn B f μ) (he : descends B E f) :
    generator ho E (eigen ho hf he) = μ • eigen ho hf he := by
  apply Subtype.ext
  funext y
  have hh : extend B (eigen ho hf he).val =ᶠ[𝓝 y.val] f :=
    (ho.eventually_mem y.property).mono fun _ hy => extend_mem _ hy
  rw [generator_apply,lap_congr hh,hf.2 _ y.property]
  rfl

def visible (B : Set Point) (E : Point → Point → Prop) (x d : Point) (μ : ℝ) :=
  ∃ f, EigenOn B f μ ∧ descends B E f ∧ gradient f x ⬝ᵥ d ≠ 0

/-- The spectral test only uses eigenfunctions that respect every
identification. A finite time rank forces a finite visible spectrum. -/
theorem finite_spectrum (ho : IsOpen B) (hi : IsOpen I) (ht : I.Nonempty) (hx : x ∈ B)
    (hf : FiniteDimensional ℝ (traces B E I x d)) :
    Set.Finite {μ | visible B E x d μ} := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨P,hP,h⟩ := probe_polynomial (ho := ho) hi ⟨x,hx⟩ d ⟨t,ht⟩ hf
  apply (finite_setOfPred_isRoot hP).subset
  rintro μ ⟨f,hf,he,hn⟩
  have hv := eigen_value ho hf he
  have hh := h (eigen ho hf he) ⟨X - C μ,monic_X_sub_C μ,by
    rw [map_sub,aeval_X,aeval_C,LinearMap.sub_apply,Module.algebraMap_end_apply,hv,sub_self]⟩
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul hv,map_smul,smul_eq_mul] at hh
  refine (mul_eq_zero.mp hh).resolve_right ?_
  have hg : extend B (eigen ho hf he).val =ᶠ[𝓝 x] f :=
    (ho.eventually_mem hx).mono fun _ hy => extend_mem _ hy
  change gradient (extend B (eigen ho hf he).val) x ⬝ᵥ d ≠ 0
  rw [grad_congr hg]
  exact hn

end Frequencies
end Heat.Flows
