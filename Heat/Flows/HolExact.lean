module

public import Heat.Flows.HolProject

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


/-- Every closed 1-form on the space-time image of a regular quadratic
pair has a global primitive. Lift to the convex physical domain and
descend by the reversed-path identity to avoid a choice of sheet. -/
theorem exact_form (h : Model a b r s d A) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ x ∈ B, regular a b x) (hi : IsOpen I) (hj : IsPreconnected I)
    (hd : ∀ v ∈ I ×ˢ (pair a b '' B), closedAt D v) :
    ∃ G : Space → ℝ, ∀ v ∈ I ×ˢ (pair a b '' B), HasFDerivAt G (D v) v := by
  obtain ⟨g,hg⟩ := primitive (φ := project a b) (D := D) (hi.prod ho) (hj.convex.prod hc)
    (fun _ hv => hd _ ⟨hv.1,mem_image_of_mem _ hv.2⟩) (fun _ _ => project_smooth h _)
  have hm : ∀ z ∈ pair a b '' B, ∃ x ∈ B, pair a b x = z := fun _ hz => hz
  choose! rep hb hp using hm
  let G := fun y : Space => g (y.1,rep y.2)
  have hG (t) (ht : t ∈ I) (x) (hx : x ∈ B) : G (t,pair a b x) = g (t,x) :=
    descent h hc hg ht (hb _ (mem_image_of_mem _ hx)) hx (hp _ (mem_image_of_mem _ hx))
  refine ⟨G,?_⟩
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  change z ∈ pair a b '' B at hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨σ,hσ,ha,he⟩ := analytic_section (h.first.analytic x) (h.second.analytic x) (hr x hx)
  let S : Space → ℝ × Point := fun v => (v.1,σ v.2)
  have hu : S (t,pair a b x) ∈ I ×ˢ B := ⟨ht,by change σ (pair a b x) ∈ B; rwa [hσ]⟩
  have hs : DifferentiableAt ℝ S (t,pair a b x) := differentiableAt_fst.prodMk
    (ha.differentiableAt.comp (t,pair a b x) differentiableAt_snd)
  have hh : project a b ∘ S =ᶠ[𝓝 (t,pair a b x)] id :=
    (continuousAt_snd.eventually he).mono fun _ hv => Prod.ext rfl hv
  apply recover (σ := S) (hg _ hu) ((project_smooth h _).differentiableAt (by norm_num)) hs hh
  filter_upwards [hs.continuousAt.eventually ((hi.prod ho).mem_nhds hu),hh] with v hv hv'
  exact (congrArg G hv'.symm).trans (hG _ hv.1 _ hv.2)

end Hol
end Heat.Flows
