module

public import Heat.Flows.FixedConstant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

open Polynomial

lemma combine {v : ℝ → Scalar} (hu : CaloricOn B I u) (hv : CaloricOn B I v)
    (r s : ℝ) : CaloricOn B I (fun t x => r*u t x + s*v t x) := by
  intro t ht x hx
  obtain ⟨h₁,h₂⟩ := hu t ht x hx
  obtain ⟨h₃,h₄⟩ := hv t ht x hx
  refine ⟨(contDiffAt_const.mul h₁).add (contDiffAt_const.mul h₃),?_⟩
  apply ((h₂.const_mul r).fun_add (h₄.const_mul s)).congr_deriv
  simpa only [add_zero] using (lap_affine h₁ h₃ r s 0).symm

def response (P : ℝ[X]) (u : ℝ → Scalar) (t : ℝ) (x : Point) :=
  ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * ((timeLap^[j] u) t x)

lemma response_heat (ho : IsOpen B) (hi : IsOpen I) (hu : solves B E I u) (P : ℝ[X]) :
    CaloricOn B I (response P u) ∧
      ∀ t ∈ I, ∀ x ∈ B, gradient (response P u t) x = applied P u x t := by
  unfold response applied
  generalize Finset.range (P.natDegree+1) = S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor
    · intro t _ x _
      exact ⟨contDiffAt_const,by
        simpa [laplacian,coordinate] using hasDerivAt_const t (0 : ℝ)⟩
    intro t _ x _
    ext
    simp [gradient,coordinate]
  | @insert j S hj ih =>
    let w := fun t x => ∑ n ∈ S, P.coeff n * ((timeLap^[n] u) t x)
    have hv := (iterated ho hi hu j).1.heat
    have hw : CaloricOn B I w := ih.1
    simp only [Finset.sum_insert hj]
    constructor
    · simpa only [one_mul] using combine hv hw (P.coeff j) 1
    intro t ht x hx
    have he := grad_affine ((hv t ht x hx).1.differentiableAt (by decide))
      ((hw t ht x hx).1.differentiableAt (by decide)) (P.coeff j) 1 0
    simp only [add_zero] at he
    have hh : gradient (w t) x = _ := ih.2 t ht x hx
    simpa only [one_mul,one_smul,hh] using he

lemma spatial_constant (ho : IsOpen B) (hc : IsPreconnected B) (hi : IsOpen I)
    (hu : solves B E I u) {P : ℝ[X]} (hP : ∀ x ∈ B, annihilates B E I x P)
    (ht : t ∈ I) : ∃ c, ∀ x ∈ B, response P u t x = c := by
  obtain ⟨hw,hg⟩ := response_heat ho hi hu P
  have hd (x) (hx : x ∈ B) := (hw t ht x hx).1.differentiableAt (by decide)
  apply ho.exists_is_const_of_fderiv_eq_zero hc
    (fun x hx => (hd x hx).differentiableWithinAt)
  intro x hx
  apply ContinuousLinearMap.ext
  intro v
  rw [derivative_dot (hd _ hx),hg _ ht _ hx,hP _ hx u hu _ ht,zero_dotProduct]
  rfl


theorem forcing (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I)
    (hu : solves B E I u) {P : ℝ[X]} (hP : ∀ x ∈ B, annihilates B E I x P) :
    ∀ s ∈ I, ∀ x ∈ B, response P u s x = response P u t p := by
  have hw := (response_heat ho hi hu P).1
  have hconst := fun s hs => spatial_constant ho hc hi hu hP (t := s) hs
  have hd (s) (hs : s ∈ I) : HasDerivAt (fun r => response P u r p) 0 s := by
    obtain ⟨c,he⟩ := hconst s hs
    apply (hw s hs p hx).2.congr_deriv
    have hh : response P u s =ᶠ[𝓝 p] fun _ => c := (ho.eventually_mem hx).mono he
    rw [lap_congr hh]
    simp [laplacian,coordinate]
  intro s hs x hx'
  obtain ⟨c,he⟩ := hconst s hs
  exact (he x hx').trans ((he p hx).symm.trans (constant_on_interval hi hj hd s hs t ht))

theorem response_time (ho : IsOpen B) (hi : IsOpen I) (hu : solves B E I u) (P : ℝ[X])
    (ht : t ∈ I) (hp : p ∈ B) :
    (∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * iteratedDeriv j (fun s => u s p) t) =
      response P u t p := by
  unfold response
  exact Finset.sum_congr rfl fun i _ => by rw [hu.1.iterated_time ho hi hp i ht]

theorem scalar_equation (h : Chart B a b) (hc : IsPreconnected B) (hp : p ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I)
    (hr : ∀ x ∈ B, ∀ v, direction a b x v → small B (fibres a b) I x v 3) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ 3 ∧
      ∀ u, solves B (fibres a b) I u → ∃ c : ℝ, ∀ s ∈ I, ∀ x ∈ B,
        (∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * iteratedDeriv j (fun r => u r x) s) = c := by
  obtain ⟨P,hm,hd,he⟩ := constant_polynomial h hc ⟨p,hp⟩ hi hj ht hr
  exact ⟨P,hm,hd,fun u hu => ⟨response P u t p,fun _ hs _ hx =>
    (response_time h.dom hi hu P hs hx).trans (forcing h.dom hc hp hi hj ht hu he _ hs _ hx)⟩⟩

end Fixed
end Heat.Flows
