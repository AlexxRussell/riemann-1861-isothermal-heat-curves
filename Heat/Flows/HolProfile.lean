module

public import Heat.Flows.HolLift
public import Heat.Flows.SplitColumns

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}


lemma lift_heat (ho : IsOpen U) (hi : IsOpen I) (hf : Good U I F)
    (he : RealHeat U I c u F) (hh : Primitive U I c u F h) :
    ComplexHeat (coords '' U) I c u (lift F h) := by
  refine ⟨fun _ ht => lift_hol ho hf hh ht,?_,?_⟩
  · rintro t ht _ ⟨z,hz,rfl⟩
    exact lift_time ho hf he hh ht hz
  rintro t ht _ ⟨z,hz,rfl⟩
  exact lift_joint ho hi hf hh ht hz

lemma ComplexHeat.real_good (hg : ComplexHeat (coords '' U) I c u G) :
    Good U I (fun t => realPart (G t)) := by
  refine ⟨fun t ht z hz => real_analytic (hg.hol t ht _ (mem_image_of_mem _ hz)),?_⟩
  intro t ht z hz
  have hp : ContDiffAt ℝ ∞ (fun v : Space => (v.1,coords v.2)) (t,z) :=
    contDiffAt_fst.prodMk (coords.contDiff.contDiffAt.comp (t,z) contDiffAt_snd)
  have hd := (hg.joint t ht _ (mem_image_of_mem _ hz)).comp (t,z) hp
  exact Complex.reCLM.contDiff.contDiffAt.comp (t,z) hd

lemma ComplexHeat.real_heat (hg : ComplexHeat (coords '' U) I c u G) :
    RealHeat U I c u (fun t => realPart (G t)) := by
  intro t ht z hz
  have hw := mem_image_of_mem coords hz
  have hj := hg.hol _ ht _ hw
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg.time _ ht _ hw)
  exact ⟨real_harmonic hj,hd.congr_deriv (components c u hj).1⟩

/-- Normalizing the imaginary part at just one point removes exactly
the freedom to add a single imaginary constant to the heat profile. -/
theorem profile (hm : Model a b u 0 ![1,0,1] (base c u))
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ x ∈ B, regular a b x)
    (hi : IsOpen I) (hj : IsPreconnected I) (s : ℝ) (z : Labels) :
    Good (pair a b '' B) I F ∧ Equations (pair a b '' B) I u 0 ![1,0,1] (base c u) F ↔
      ∃ G, ComplexHeat (coords '' (pair a b '' B)) I c u G ∧
        imagPart (G s) z = 0 ∧ ∀ t ∈ I, EqOn (F t) (realPart (G t)) (pair a b '' B) := by
  have hb := (domain hm ho hc hr).1
  constructor
  · rintro ⟨hf,hf'⟩
    have he := (equations hf).mp hf'
    obtain ⟨h,hh,h₀⟩ := primitive_normalized hm ho hc hr hi hj hf he (s,z)
    refine ⟨_,lift_heat hb hi hf he hh,?_,?_⟩
    · rwa [im_lift]
    intro t _
    rw [re_lift]
    exact fun _ _ => rfl
  rintro ⟨G,hg,_,he⟩
  exact ⟨hg.real_good.congr hb hi (fun _ ht => (he _ ht).symm),
    same_equations hb hi (fun _ ht => (he _ ht).symm) ((equations hg.real_good).mpr hg.real_heat)⟩

end Hol
end Heat.Flows
