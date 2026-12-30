module

public import Heat.Flows.SplitScalar

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


def col (a : ℝ → ℝ) (k : ℝ) (z : Labels) : Point := ![a (z 0), k*z 1, 0]
def last : Point := ![0,0,1]

lemma col_action (a : ℝ → ℝ) (c d k : ℝ)
    (hw : AnalyticAt ℝ (W t) (z 0)) (hv : AnalyticAt ℝ (V t) (z 0)) :
    normal (affine W V t) z ⬝ᵥ last = 0 ∧
    normal (affine W V t) z ⬝ᵥ col a k z + fderiv ℝ (affine W V t) z ![c,d] =
      L a c (W t) (z 0) + d*V t (z 0) + z 1 * L a (c+2*k) (V t) (z 0) := by
  obtain ⟨h₁,h₂⟩ := affine_jet hw hv c d
  unfold affine
  rw [h₁,h₂]
  simp only [last,col,dot₃,Matrix.cons_val,L]
  constructor <;> ring

lemma equations_affine (ho : IsOpen U) (hw : Good (proj 0 U) I W) (hv : Good (proj 0 U) I V) :
    Equations U I c d last (col a k) (affine W V) ↔
      (∀ t ∈ I, ∀ x ∈ proj 0 U, time W t x = L a c (W t) x + d*V t x) ∧
        HeatOn (proj 0 U) I a (c+2*k) V := by
  have e (t) (ht : t ∈ I) (z) (hz : z ∈ U) :=
    col_action a c d k (hw.spatial t ht _ (mem_proj 0 hz)) (hv.spatial t ht _ (mem_proj 0 hz))
  have h (t) (ht : t ∈ I) (z) (hz : z ∈ U) :
      HasDerivAt (fun s => affine W V s z)
        (time W t (z 0) + z 1 * time V t (z 0)) t :=
    (hw.has_time ht (mem_proj 0 hz)).add ((hv.has_time ht (mem_proj 0 hz)).const_mul _)
  constructor
  · intro he
    have eq (t) (ht : t ∈ I) := separate (w := time W t) (v := time V t)
      (p := fun x => L a c (W t) x + d*V t x) (q := L a (c+2*k) (V t)) ho
      (fun z hz => ((h t ht z hz).unique (he t ht z hz).2.2).trans (e t ht z hz).2)
    exact ⟨fun _ ht _ hx => (eq _ ht _ hx).1, hv,fun _ ht _ hx => (eq _ ht _ hx).2⟩
  rintro ⟨hw',hv'⟩ t ht z hz
  refine ⟨((hw.affine hv).spatial _ ht _ hz).contDiffAt,(e t ht z hz).1,
    (h t ht z hz).congr_deriv ?_⟩
  rw [hw' t ht _ (mem_proj 0 hz),hv'.equation t ht _ (mem_proj 0 hz),(e t ht z hz).2]

end Split
end Heat.Flows
