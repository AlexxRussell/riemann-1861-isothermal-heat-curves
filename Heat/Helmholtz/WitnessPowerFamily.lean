module

public import Heat.Helmholtz.WitnessPowerTrace

@[expose] public section

/-! A single nonflat Gram curve gives a genuinely nonquadratic family in Class 5. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

variable {k : ℕ} {F P Q T : Scalar}


lemma Profile.graph (h : Profile k F P Q T) :
    Graph A (B k F) (C k F) (slope k F) A 1 ((k:ℝ)^2) ((k+1:ℝ)^2) := by
  have hk : (2:ℝ) ≤ k := by exact_mod_cast h.degree
  refine ⟨⟨by nlinarith,by nlinarith,by nlinarith⟩,
    Flows.Cubic.mode_A,h.second,h.third,fun p => ?_⟩
  have ha := Flows.Cubic.mode_A.1.differentiable (by decide) p
  have hb := h.second.1.differentiable (by decide) p
  unfold C slope
  rw [Heat.Weighted.grad_add (ha.fun_pow (k+1)) (ha.fun_mul hb),Heat.Weighted.grad_mul ha hb]
  change gradient ((fun t : ℝ => t^(k+1)) ∘ A) p + _ = _
  rw [Heat.Weighted.grad_scalar ha (show DifferentiableAt ℝ (fun z : ℝ => z^(k+1)) (A p)
      by fun_prop),monomial,add_smul,add_assoc]

lemma Profile.branch (_ : Profile k F P Q T) (hu : U.Nonempty) :
    Branch.HasInverse U A (B k F) (C k F) :=
  bilinear_branch (f:=fun t => t^(k+1)) (fun _ => analyticAt_id.pow _) (fun _ => rfl) hu

lemma Profile.nonquadric (h : Profile k F P Q T) (ho : IsOpen U) (hp : p ∈ U)
    (hr : regular A (B k F) p) : Hol.Cube.NoQuadric U A (B k F) (C k F) :=
  power_graph (Nat.succ_le_succ h.degree) ho hp Flows.Cubic.mode_A.1.contDiffAt
    h.second.1.contDiffAt hr

lemma Profile.present_slope (h : Profile k F P Q T) (hr : regular A (B k F) p) :
    Present (slope k F) := by
  have ha := Reg.eigen_analytic isOpen_univ (Flows.Cubic.mode_A.onSet univ)
  have hb := Reg.eigen_analytic isOpen_univ (h.second.onSet univ)
  refine ⟨fun x => (analyticAt_const.mul ((ha x (mem_univ x)).pow k)).add (hb x (mem_univ x)),?_⟩
  by_contra! he
  have hg := Hol.Cube.identity isOpen_univ (mem_univ p)
    Flows.Cubic.mode_A.1.contDiffAt h.second.1.contDiffAt hr
    (F:=fun u v => (k+1:ℝ)*u^k+v)
    (by intro x; apply ContDiffAt.analyticAt; fun_prop) (fun x _ => he x)
  have h₁ := hg 1 1
  have h₂ := hg 1 0
  linarith

theorem Profile.family (h : Profile k F P Q T) (hv : ∃ p, wedge A (B k F) p ≠ 0) :
    Family A (B k F) (C k F) 1 ((k:ℝ)^2) ((k+1:ℝ)^2) := by
  obtain ⟨p,hp⟩ := hv
  refine ⟨⟨_,_,h.graph,h.present_slope (first_regular (wedge_first hp)),?_,![0,1,0],?_⟩,p,hp⟩
  · exact fun x => Reg.eigen_analytic isOpen_univ (Flows.Cubic.mode_A.onSet univ) x (mem_univ x)
  norm_num [A,Flows.Cubic.A]

end Power

end Heat.Helmholtz.Witness
