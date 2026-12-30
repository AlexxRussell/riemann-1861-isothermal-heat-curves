module

public import Heat.Flows.FlatRows

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

variable {U : Set Labels} {u v : Row p} {r s k : germs p} {H : Hessian p}


/-- Germs represented on a specified domain. Keeping the same domain
through differentiation and algebra lets the spectral parameter vary freely. -/
def Wide (U : Set Labels) (f : germs p) : Prop :=
  ∃ F, ∃ h : AnalyticAt ℝ F p, Bivariate.atPoint h = f ∧ AnalyticOnNhd ℝ F U

lemma Wide.const (t : ℝ) : Wide U (scalar p t) :=
  ⟨fun _ => t,analyticAt_const,rfl,fun _ _ => analyticAt_const⟩

lemma Wide.zero : Wide U (0 : germs p) := Wide.const 0

lemma Wide.plus (hf : Wide U f) (hg : Wide U g) : Wide U (f+g) := by
  obtain ⟨F,hF,rfl,hf⟩ := hf
  obtain ⟨G,hG,rfl,hg⟩ := hg
  exact ⟨_,hF.add hG,rfl,fun _ hz => (hf _ hz).add (hg _ hz)⟩

lemma Wide.minus (hf : Wide U f) (hg : Wide U g) : Wide U (f-g) := by
  obtain ⟨F,hF,rfl,hf⟩ := hf
  obtain ⟨G,hG,rfl,hg⟩ := hg
  exact ⟨_,hF.sub hG,rfl,fun _ hz => (hf _ hz).sub (hg _ hz)⟩

lemma Wide.neg (hf : Wide U f) : Wide U (-f) := by
  obtain ⟨F,hF,rfl,hf⟩ := hf
  exact ⟨_,hF.neg,rfl,fun _ hz => (hf _ hz).neg⟩

lemma Wide.times (hf : Wide U f) (hg : Wide U g) : Wide U (f*g) := by
  obtain ⟨F,hF,rfl,hf⟩ := hf
  obtain ⟨G,hG,rfl,hg⟩ := hg
  exact ⟨_,hF.mul hG,rfl,fun _ hz => (hf _ hz).mul (hg _ hz)⟩

lemma Wide.derive (hf : Wide U f) (d : Labels) : Wide U (diff d f) := by
  obtain ⟨F,hF,rfl,hf⟩ := hf
  exact ⟨_,step_analytic hF d,rfl,fun _ hz => step_analytic (hf _ hz) d⟩

def WideRow (U : Set Labels) (w : Row p) := ∀ i, Wide U (w i)

lemma WideRow.zero : WideRow U (0 : Row p) := fun _ => Wide.zero

lemma WideRow.base (i : Fin 4) : WideRow U (basis p i) := by
  intro j
  rw [value_basis]
  exact Wide.const _

lemma WideRow.plus (hu : WideRow U u) (hv : WideRow U v) : WideRow U (u+v) :=
  fun _ => (hu _).plus (hv _)

lemma WideRow.minus (hu : WideRow U u) (hv : WideRow U v) : WideRow U (u-v) :=
  fun _ => (hu _).minus (hv _)

lemma WideRow.neg (hu : WideRow U u) : WideRow U (-u) := fun _ => (hu _).neg

lemma Wide.scale (hf : Wide U f) (hu : WideRow U u) : WideRow U (f • u) :=
  fun _ => hf.times (hu _)

def WideTable (U : Set Labels) (A : Table p) := ∀ i, WideRow U (A i)

lemma WideTable.act {A : Table p} (ha : WideTable U A) (hu : WideRow U u) (d : Labels) :
    WideRow U (cov d A u) := by
  rw [cov,Fin.sum_univ_four]
  have hd : WideRow U (fun i => diff d (u i)) := fun i => (hu i).derive d
  exact hd.plus (((((hu 0).scale (ha 0)).plus ((hu 1).scale (ha 1))).plus
    ((hu 2).scale (ha 2))).plus ((hu 3).scale (ha 3)))

end Flat
end Reduced
end Heat.Flows
