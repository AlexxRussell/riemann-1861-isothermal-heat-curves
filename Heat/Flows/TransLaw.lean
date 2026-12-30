module

public import Heat.Flows.TransGlobal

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


def profile (a b : Scalar) (L M : ℝ → ℝ → ℝ) (t : ℝ) (x : Point) :=
  L t (a x) + b x * M t (a x)

lemma lap (h : LineChart B a b A vertical W 0) (hx : x ∈ B)
    (hl : AnalyticAt ℝ (L t) (a x)) (hm : AnalyticAt ℝ (M t) (a x)) :
    laplacian (profile a b L M t) x =
      LineChart.reduce A W (affine L M t) (pair a b x) := by
  let q := pair a b x
  have hg : AnalyticAt ℝ (affine L M t) q :=
    (analytic_scalar (z := q) 0 hl).add ((pick_analytic 1 q).mul
      (analytic_scalar (z := q) 0 hm))
  have hz : LineChart.transverse vertical 0 (affine L M t) q = 0 := by
    have hh := (col_action (fun _ => 0) 0 0 0 (z := q) (W := L) (V := M) hl hm).1
    rw [LineChart.transverse,vertical,hh,Pi.zero_apply,map_zero,add_zero]
  obtain ⟨r,hr⟩ := h.image _ hx
  change laplacian ((affine L M t) ∘ pair a b) x = _
  rw [h.expression hx hg.contDiffAt Filter.EventuallyEq.rfl hr,hz,mul_zero,add_zero]

lemma velocity (hl : Good (a '' B) I L) (hm : Good (a '' B) I M)
    (ht : t ∈ I) (hx : x ∈ B) (b : Scalar) :
    HasDerivAt (fun s => profile a b L M s x)
      (time L t (a x) + b x * time M t (a x)) t :=
  (hl.has_time ht (mem_image_of_mem _ hx)).fun_add
    ((hm.has_time ht (mem_image_of_mem _ hx)).const_mul _)

def LawOn (S : Set Labels) (I : Set ℝ) (A : Labels → Point) (W : Labels → Labels)
    (L M : ℝ → ℝ → ℝ) :=
  ∀ t ∈ I, ∀ q ∈ S, time L t (q 0) + q 1 * time M t (q 0) =
    LineChart.reduce A W (affine L M t) q

lemma law (h : LineChart B a b A vertical W 0) (hi : IsOpen I)
    (hl : Good (a '' B) I L) (hm : Good (a '' B) I M)
    (hu : ClassicalOn B I u) (he : Snapshot.Agrees B I u (profile a b L M)) :
    LawOn (pair a b '' B) I A W L M := by
  rintro t ht _ ⟨x,hx,rfl⟩
  have h₀ := (hu.heat t ht x hx).2
  have h₁ := h₀.congr_of_eventuallyEq (show (fun s => profile a b L M s x) =ᶠ[𝓝 t]
    (fun s => u s x) from (hi.eventually_mem ht).mono fun _ hs => (he _ hs hx).symm)
  rw [lap_congr ((he t ht).eventuallyEq_of_mem (h.dom.mem_nhds hx)),
    lap h hx (hl.spatial _ ht _ (mem_image_of_mem _ hx))
      (hm.spatial _ ht _ (mem_image_of_mem _ hx))] at h₁
  exact (velocity hl hm ht hx b).unique h₁

end Transnormal
end Heat.Flows
