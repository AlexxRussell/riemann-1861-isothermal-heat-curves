module

public import Heat.Flows.ConnectionProfile
public import Heat.Flows.FlatEigen

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection

open Reduced
variable {M N : Law} {n : ℕ} {Z : FiniteHeat.Coeff n →L[ℝ] FiniteHeat.Coeff n}
    {f : Labels → Data (FiniteHeat.Coeff n)}


variable {B U : Set Point} {a b : Scalar} {x : Point}
    {A H : Labels → Point} {W V : Labels → Labels}


def column (a b : Scalar) (f : Labels → Data (FiniteHeat.Coeff n)) (x : Point) :=
  f (pair a b x) 0

lemma pull_smooth (h : LineChart B a b A H W V) (hx : x ∈ B)
    (hf : Follows M N Z f (pair a b x)) (k : ℕ) :
    ContDiffAt ℝ k (column a b f) x :=
  contDiffAt_pi.mpr fun j => (hf.smooth 0 j k).comp x (Flat.labels h hx).contDiffAt

lemma pull_gradient (h : LineChart B a b A H W V) (hx : x ∈ B)
    (hf : Follows M N Z f (pair a b x)) (j : Fin n) :
    gradient (fun y => column a b f y j) x =
      f (pair a b x) 1 j • gradient a x + f (pair a b x) 2 j • gradient b x := by
  have he := grad_chain (h.first _ hx).differentiableAt (h.second _ hx).differentiableAt
    ((hf.smooth 0 j 1).differentiableAt (by simp))
  rw [← show step e₁ (component f 0 j) (pair a b x) = f (pair a b x) 1 j from hf.first j,
    ← show step e₂ (component f 0 j) (pair a b x) = f (pair a b x) 2 j from hf.second j]
  exact he

lemma pull_regular (h : LineChart B a b A H W V) (hx : x ∈ B)
    (hf : Follows M N Z f (pair a b x)) (hd : 2 ≤ n)
    (hi : Independent n hd (f (pair a b x))) :
    Heat.Flows.regular (fun y => column a b f y ⟨0,by omega⟩)
      (fun y => column a b f y ⟨1,by omega⟩) x :=
  (regular_transform (pull_gradient h hx hf _) (pull_gradient h hx hf _)).mpr ⟨hi,h.reg _ hx⟩

lemma pull_equation (h : LineChart B a b A H W V) (hx : x ∈ B)
    (hn : H (pair a b x) 2 ≠ 0)
    (hr : Regular (normalized H V) (evolution A W (normalized H V)) (pair a b x))
    (hf : ∀ᶠ q in 𝓝 (pair a b x), Follows (normalized H V) (evolution A W (normalized H V)) Z f q)
    (j : Fin n) : laplacian (fun y => column a b f y j) x = Z (column a b f x) j := by
  obtain ⟨r,hg⟩ := h.image x hx
  have hc : ContDiffAt ℝ 2 (component f 0 j) (pair a b x) := hf.self_of_nhds.smooth 0 j 2
  obtain ⟨hd,he⟩ := profile hf hr j
  change laplacian (component f 0 j ∘ pair a b) x = _
  rw [h.expression hx hc Filter.EventuallyEq.rfl hg,Flat.transverse_eq hc hn hd,
    mul_zero,add_zero,Flat.evolution_eq hc hd,he]
  rfl


end Connection
end Field
end Spectral
end Heat.Flows
