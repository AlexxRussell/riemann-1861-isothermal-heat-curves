module

public import Heat.Flows.CircularOrbit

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

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

def levels (B : Set Point) (b : Scalar) :=
  ∀ s ∈ r '' B, ∃ m n : ℝ, ∀ y ∈ B, r y = s → laplacian b y = m * b y + n

def base (D : Labels → ℝ) (z : Labels) : Labels := ![1/z 0,D z]

lemma Patch.line (h : Patch B b) (he : ∀ y ∈ B, laplacian b y = D (pair r b y)) :
    LineChart B r b Transnormal.axis vertical (base D) 0 := by
  refine ⟨h.dom,h.first,h.second,h.reg,?_,h.varies⟩
  intro y hy
  refine ⟨gradient b y ⬝ᵥ gradient b y,?_,?_⟩
  · apply three_coords <;>
      simp only [Transnormal.axis,gram,vertical,Split.last,cons_val,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,h.unit _ hy,h.perpendicular _ hy,mul_zero,add_zero,zero_add,mul_one]
  rw [Pi.zero_apply,smul_zero,add_zero,Heat.Flows.drift,pair,h.drift _ hy,he _ hy]
  rfl

lemma reduce (hl : AnalyticAt ℝ (L t) (p 0)) (hm : AnalyticAt ℝ (M t) (p 0)) (D : Labels → ℝ) :
    LineChart.reduce Transnormal.axis (base D) (affine L M t) p =
      radial (fun s => 1/s) (L t) (p 0) + p 1 * radial (fun s => 1/s) (M t) (p 0) +
        D p * M t (p 0) := by
  obtain ⟨he,hf⟩ := affine_jet hl hm (1/p 0) (D p)
  unfold LineChart.reduce Split.affine base
  rw [he,hf]
  simp only [Transnormal.axis,radial,dot₃,cons_val]
  ring

lemma Patch.levels (h : Patch B b) (hu : Snapshot.System B I r b u)
    (he : ∀ y ∈ B, laplacian b y = D (pair r b y)) : Circular.levels B b := by
  have hs : solves B (arcs B r b) I u :=
    ⟨hu.heat,fun _ ht => arcs_iff.mpr (hu.basic _ ht)⟩
  obtain ⟨L,M,hL,hM,hl,hh⟩ := (Transnormal.classification (h.line he) hu.conn hu.time
    Six.Pencil.Fits.arc).mp hs
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,hn⟩ := active_time h.toFrame hu hx hL hM hh
  let g := fun s : ℝ => 1/s
  refine ⟨(time M t (r x) - radial g (M t) (r x))/M t (r x),
    (time L t (r x) - radial g (L t) (r x))/M t (r x),?_⟩
  intro y hy hyx
  have hz := hl t ht (pair r b y) (mem_image_of_mem _ hy)
  rw [reduce (hL.spatial _ ht _ (mem_image_of_mem r hy))
    (hM.spatial _ ht _ (mem_image_of_mem r hy)),← he _ hy] at hz
  change time L t (r y) + b y * time M t (r y) =
    radial g (L t) (r y) + b y * radial g (M t) (r y) + laplacian b y * M t (r y) at hz
  rw [hyx] at hz
  field_simp
  linear_combination -hz

end Circular
end Transnormal
end Heat.Flows
