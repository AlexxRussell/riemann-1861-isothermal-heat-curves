module

public import Heat.Flows.TranslateCoordinates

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


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {P : Model}

lemma coordinates_apply (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E)
    (v : Coeff 4) : ((coordinates h hc he).symm v).val = view B (slice P a b v) := rfl

lemma matrix_eq (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E)
    (v : Coeff 4) :
    FiniteHeat.matrix (coordinates h hc he) v = generator P.rate P.tailRate v := by
  apply (coordinates h hc he).symm.injective
  rw [matrix_apply]
  apply Subtype.ext
  funext x
  have hw : extend B (view B (slice P a b v)) =ᶠ[𝓝 x.val] slice P a b v :=
    (h.dom.eventually_mem x.property).mono fun _ hy => extend_mem _ hy
  rw [generator_apply,coordinates_apply,lap_congr hw,slice_lap h x.property]
  rfl

def evolve (P : Model) (v : Coeff 4) (t : ℝ) : Coeff 4 :=
  ![v 0,exp (P.rate*t)*(v 1-2*P.rate*t*v 3),v 2,exp (P.tailRate*t)*v 3]

lemma initial (P : Model) (v : Coeff 4) : evolve P v 0 = v := by
  apply four_ext <;> simp [evolve]

lemma velocity (P : Model) (v : Coeff 4) (t : ℝ) :
    HasDerivAt (evolve P v) (generator P.rate P.tailRate (evolve P v t)) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const _ _
  · have hd : HasDerivAt (fun s => v 1-2*P.rate*s*v 3) (-(2*P.rate*v 3)) t := by
      compute_derivative
    have he : HasDerivAt (fun s => exp (P.rate*s)) (P.rate*exp (P.rate*t)) t := by
      compute_derivative
    change HasDerivAt _ (generator P.rate P.tailRate (evolve P v t) 1) t
    refine (he.mul hd).congr_deriv ?_
    simp only [generator,evolve,cons_val]
    rcases P.compatible with hz|hz <;> rw [hz] <;> ring
  · exact hasDerivAt_const _ _
  have he : HasDerivAt (fun s => exp (P.tailRate*s)) (P.tailRate*exp (P.tailRate*t)) t := by
    compute_derivative
  change HasDerivAt _ (generator P.rate P.tailRate (evolve P v t) 3) t
  refine (he.mul_const (v 3)).congr_deriv ?_
  simp only [generator,evolve,cons_val]
  ring

lemma evolution_eq (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E)
    (v : Coeff 4) (t : ℝ) :
    Snapshot.evolve (FiniteHeat.matrix (coordinates h hc he)) v t = evolve P v t := by
  have hd (s) (_ : s ∈ (univ : Set ℝ)) : HasDerivAt (evolve P v)
      (FiniteHeat.matrix (coordinates h hc he) (evolve P v s)) s := by
    rw [matrix_eq]
    exact velocity P v s
  obtain ⟨w,hw⟩ := Snapshot.evolve_unique _ isOpen_univ isPreconnected_univ (mem_univ 0) hd
  have hh := hw 0 (mem_univ _)
  rw [initial,Snapshot.evolve_zero] at hh
  subst w
  exact (hw _ (mem_univ _)).symm

end Translation
end Transnormal
end Heat.Flows
