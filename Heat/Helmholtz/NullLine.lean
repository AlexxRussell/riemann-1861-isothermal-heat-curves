module

public import Heat.Helmholtz.NullProfile
public import Heat.Helmholtz.SheetMode

@[expose] public section

/-! The complex null direction ℓ=(1,i,0) and the conjugate Wirtinger slope. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


variable {o : Point} {a b c : Scalar} {f : Point → ℂ} {F : Labels → ℝ}

/-- Differentiation of real-valued functions in direction (1,i,0). -/
def E (a : Scalar) (x : Point) : ℂ :=
  ((D (axis 0) a x : ℝ) : ℂ) + I * ((D (axis 1) a x : ℝ) : ℂ)

/-- The second derivative in direction (1,i,0), in real coordinates. -/
def E₂ (a : Scalar) (x : Point) : ℂ :=
  ((D (axis 0) (D (axis 0) a) x - D (axis 1) (D (axis 1) a) x : ℝ) : ℂ) +
    I * ((D (axis 0) (D (axis 1) a) x + D (axis 1) (D (axis 0) a) x : ℝ) : ℂ)

def slope (a b : Scalar) (x : Point) : ℂ := conj (E b x) / conj (E a x)

/-- Twice the derivative with respect to w=x+iy. -/
def wirtinger (f : Point → ℂ) (x : Point) := D (axis 0) f x - I*D (axis 1) f x

def polynomial (a b : Scalar) (F : Labels → ℝ) (x : Point) :=
  E (step e₁ F ∘ pair a b) x * E₂ (step e₂ F ∘ pair a b) x -
  E (step e₂ F ∘ pair a b) x * E₂ (step e₁ F ∘ pair a b) x

def hermitian (a b : Scalar) (F : Labels → ℝ) (x : Point) :=
  let y := pair a b x
  (Hess F y e₁ e₁ : ℂ) * E a x * conj (E a x) +
    (Hess F y e₁ e₂ : ℂ) * (E a x * conj (E b x) + E b x * conj (E a x)) +
    (Hess F y e₂ e₂ : ℂ) * E b x * conj (E b x)

/-- Conditions at an ordinary seed. The three null-line equations hold
as analytic identities on a neighbourhood, as in a persistent branch. -/
structure Seed (a b c : Scalar) (F : Labels → ℝ) (o : Point) : Prop where
  analytic : AnalyticAt ℝ F (pair a b o)
  graph : c =ᶠ[𝓝 o] F ∘ pair a b
  invertible : detH F (pair a b o) ≠ 0
  nonzero : E a o ≠ 0
  root : ∀ᶠ x in 𝓝 o, polynomial a b F x = 0
  null : ∀ᶠ x in 𝓝 o, hermitian a b F x = 0
  extra : ∀ᶠ x in 𝓝 o, wirtinger (slope a b) x = 0

lemma E_analytic (ha : AnalyticAt ℝ a o) : AnalyticAt ℝ (E a) o := by
  have h (i : Fin 3) : AnalyticAt ℝ (fun x => ((D (axis i) a x : ℝ) : ℂ)) o :=
    (ofRealCLM.analyticAt _).comp (anaD ha (axis i))
  exact (h 0).add (analyticAt_const.mul (h 1))

lemma slope_analytic (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hn : E a o ≠ 0) :
    AnalyticAt ℝ (slope a b) o := by
  have h {f : Scalar} (h : AnalyticAt ℝ f o) : AnalyticAt ℝ (fun x => conj (E f x)) o :=
    (conjCLE.toContinuousLinearMap.analyticAt _).comp (E_analytic h)
  exact (h hb).div (h ha) (by simpa using hn)

lemma re_ana (h : AnalyticAt ℝ f o) : AnalyticAt ℝ (fun x => (f x).re) o :=
  (reCLM.analyticAt _).comp h

lemma im_ana (h : AnalyticAt ℝ f o) : AnalyticAt ℝ (fun x => (f x).im) o :=
  (imCLM.analyticAt _).comp h

lemma D_component (h : AnalyticAt ℝ f o) (u : Point) (L : ℂ →L[ℝ] ℝ) :
    D u (fun x => L (f x)) o = L (D u f o) := by
  unfold D
  change fderiv ℝ (L ∘ f) o u = _
  rw [fderiv_comp o L.differentiableAt h.differentiableAt,L.fderiv]
  rfl

end Heat.Helmholtz.Null
