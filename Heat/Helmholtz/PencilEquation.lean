module

public import Heat.Helmholtz.Polarization

@[expose] public section

/-! Suppose that the anisotropic Euler operator L in the image plane
satisfies (L + 2α)(L + 2β) |k|² = 0, with k holomorphic and nonzero.
Write g = k' / k and u = k'' / k. After division by |k|² the equation
is separately linear in the pairs (u,g) and (conj u,conj g). -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


def euler (A B x y : ℂ) := A*x + B*y

def drift (A B x y : ℂ) := (5*A^2+B^2)*x + 6*A*B*y

def bilinear (A B x y u g v h : ℂ) :=
  euler A B x y ^ 2 * u + euler A B y x ^ 2 * v +
  2*euler A B x y * euler A B y x * g*h +
  drift A B x y * g + drift A B y x * h + 4*(A^2-B^2)

def diagonal (A B : ℂ) (u g : ℂ → ℂ) (z : ℂ) :=
  bilinear A B z (conj z) (u z) (g z) (conj (u z)) (conj (g z))

def slopeG (A B y h x : ℂ) :=
  drift A B x y + 2*euler A B x y * euler A B y x * h

def rightG (A B y v h x : ℂ) :=
  -(euler A B y x ^ 2 * v + drift A B y x * h + 4*(A^2-B^2))

lemma row {A B x y u g v h : ℂ} (he : bilinear A B x y u g v h = 0) :
    euler A B x y ^ 2 * u + slopeG A B y h x * g = rightG A B y v h x := by
  unfold bilinear at he
  unfold slopeG rightG
  linear_combination he

variable {A B p : ℂ} {u g : ℂ → ℂ}

lemma polarize_diagonal (hu : AnalyticAt ℂ u p) (hg : AnalyticAt ℂ g p)
    (hd : ∀ᶠ z in 𝓝 p, diagonal A B u g z = 0) :
    ∀ᶠ y in 𝓝 p, ∀ᶠ x in 𝓝 p,
      bilinear A B x (conj y) (u x) (g x) (conj (u y)) (conj (g y)) = 0 := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    (hu.eventually_analyticAt.and (hg.eventually_analyticAt.and hd))
  let F := fun x y => bilinear A B x y (u x) (g x) (mirror u y) (mirror g y)
  have hf (f k : ℂ → ℂ) (t : ℂ) (af : AnalyticAt ℂ f t) (ak : AnalyticAt ℂ k t)
      (hf : dist (f t) p < r) (hk : dist (k t) (conj p) < r) :
      AnalyticAt ℂ (fun z => F (f z) (k z)) t := by
    obtain ⟨a,b,_⟩ := he hf
    obtain ⟨c,d,_⟩ := he (y := conj (k t)) (by rw [← dist_conj_conj,conj_conj]; exact hk)
    have a' : AnalyticAt ℂ (fun z => u (f z)) t := a.comp af
    have b' : AnalyticAt ℂ (fun z => g (f z)) t := b.comp af
    have c' : AnalyticAt ℂ (fun z => mirror u (k z)) t := (mirror_analytic c).comp ak
    have d' : AnalyticAt ℂ (fun z => mirror g (k z)) t := (mirror_analytic d).comp ak
    unfold F bilinear euler drift
    fun_prop
  have hz (z : ℂ) (h : dist z p < r) : F z (conj z) = 0 := by
    simpa only [F,mirror,conj_conj,diagonal] using (he h).2.2
  have hh : ∀ᶠ x in 𝓝 p, dist x p < r/4 :=
    Metric.ball_mem_nhds p (by positivity)
  filter_upwards [hh] with y hy
  filter_upwards [hh] with x hx
  simpa only [F,mirror,conj_conj] using polarize hf hz hx hy

end Heat.Helmholtz.Hol
