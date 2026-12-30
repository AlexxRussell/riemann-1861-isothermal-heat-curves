module

public import Heat.Helmholtz.Cramer

@[expose] public section

/-! The cleared polarized equation in the image plane for the
irreducible cubic. Rows are polynomial in both image coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


def aa (c x y : ℂ) := (x-y)*(x*(x-y)+2*c)^2
def cc (c x y : ℂ) := 2*(x-y)*(x*(x-y)+2*c)*(y*(x-y)-2*c)
def dd (c x y : ℂ) := 7*x*(x-y)^3+12*c*(x-y)^2-8*c^2
def bb (c y g x : ℂ) := dd c x y + cc c x y*g
def rr (c y v g x : ℂ) := aa c y x*v + dd c y x*g - 8*(x-y)^3

def eqn (c x y u g v h : ℂ) :=
  aa c x y * u - aa c y x * v + cc c x y * g*h +
    dd c x y * g - dd c y x * h + 8*(x-y)^3

lemma swap (c x y u g v h : ℂ) :
    eqn c x y u g v h = -eqn c y x v h u g := by
  unfold eqn
  rw [show cc c x y = -cc c y x by unfold cc; ring]
  ring

lemma to_row {c x y u g v h : ℂ} (he : eqn c x y u g v h = 0) :
    aa c x y * u + bb c y h x * g = rr c y v h x := by
  unfold eqn at he
  unfold bb rr
  linear_combination he

variable {c p q : ℂ} {u g v h : ℂ → ℂ}

/-- Both families of rows are available as germs. -/
structure System (c p q : ℂ) (u g v h : ℂ → ℂ) : Prop where
  hu : AnalyticAt ℂ g p
  hv : AnalyticAt ℂ h q
  du : ∀ᶠ x in 𝓝 p, u x = deriv g x + g x ^ 2
  dv : ∀ᶠ y in 𝓝 q, v y = deriv h y + h y ^ 2
  rows : ∀ᶠ y in 𝓝 q, ∀ᶠ x in 𝓝 p, eqn c x y (u x) (g x) (v y) (h y) = 0
  cols : ∀ᶠ x in 𝓝 p, ∀ᶠ y in 𝓝 q, eqn c x y (u x) (g x) (v y) (h y) = 0

lemma System.flip (s : System c p q u g v h) : System c q p v h u g := by
  refine ⟨s.hv,s.hu,s.dv,s.du,?_,?_⟩
  · filter_upwards [s.cols] with x hx
    filter_upwards [hx] with y hy
    rw [swap,hy,neg_zero]
  filter_upwards [s.rows] with y hy
  filter_upwards [hy] with x hx
  rw [swap,hx,neg_zero]

end Heat.Helmholtz.Hol.Cube
