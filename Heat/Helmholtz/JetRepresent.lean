module

public import Heat.Helmholtz.JetVary

@[expose] public section

/-! A complex analytic germ can be read componentwise. This identification respects polynomial evaluation. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point} {F G : Point → ℂ} {a : Scalar} {z w : GA p} {ι : Type*}

def solid (p : Point) : ℂ →+* GA p where
  toFun c := ⟨const p c.re,const p c.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' := by intro c d; apply QuadraticAlgebra.ext <;> simp
  map_mul' := by intro c d; apply QuadraticAlgebra.ext <;> simp; ring

def Uses (z : GA p) (F : Point → ℂ) :=
  z.re.val = ((fun y => (F y).re) : Germ (𝓝 p) ℝ) ∧
  z.im.val = ((fun y => (F y).im) : Germ (𝓝 p) ℝ)

def complexAt (h : AnalyticAt ℝ F p) : GA p :=
  ⟨Null.atPoint ((Complex.reCLM.analyticAt _).comp h),
    Null.atPoint ((Complex.imCLM.analyticAt _).comp h)⟩

lemma complexAt_uses (h : AnalyticAt ℝ F p) : Uses (complexAt h) F := ⟨rfl,rfl⟩

lemma read_complexAt (h : AnalyticAt ℝ F p) : read p (complexAt h) = F p := rfl

lemma Uses.solid (p : Point) (c : ℂ) : Uses (ScalarJet.solid p c) (fun _ => c) := ⟨rfl,rfl⟩

lemma Uses.lift (h : AnalyticAt ℝ a p) :
    Uses (ScalarJet.lift p (Null.atPoint h)) (fun y => (a y : ℂ)) := ⟨rfl,rfl⟩

lemma Uses.add (h : Uses z F) (k : Uses w G) :
    Uses (z+w) (fun y => F y + G y) := by
  rw [Uses,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  simp only [Subring.coe_add,h.1,h.2,k.1,k.2]
  exact ⟨rfl,rfl⟩

lemma Uses.mul (h : Uses z F) (k : Uses w G) :
    Uses (z*w) (fun y => F y * G y) := by
  rw [Uses,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero,
    neg_one_mul,neg_mul,←sub_eq_add_neg]
  change z.re.val * w.re.val - z.im.val * w.im.val = _ ∧
    z.re.val * w.im.val + z.im.val * w.re.val = _
  rw [h.1,h.2,k.1,k.2]
  constructor
  · change ((fun y => (F y).re * (G y).re - (F y).im * (G y).im) : Germ (𝓝 p) ℝ) = _
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun y => (Complex.mul_re (F y) (G y)).symm
  change ((fun y => (F y).re * (G y).im + (F y).im * (G y).re) : Germ (𝓝 p) ℝ) = _
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun y => by simp [Complex.mul_im]

lemma Uses.eq_zero (h : Uses z F) (he : ∀ᶠ y in 𝓝 p, F y = 0) : z = 0 := by
  apply QuadraticAlgebra.ext
  · apply Subtype.ext
    rw [h.1]
    exact Germ.coe_eq.mpr (he.mono fun _ hy => congrArg Complex.re hy)
  apply Subtype.ext
  rw [h.2]
  exact Germ.coe_eq.mpr (he.mono fun _ hy => congrArg Complex.im hy)

lemma Uses.sum [Fintype ι] {U : ι → GA p} {A : ι → Point → ℂ}
    (h : ∀ i, Uses (U i) (A i)) : Uses (∑ i, U i) (fun y => ∑ i, A i y) := by
  classical
  suffices ∀ S : Finset ι, Uses (∑ i ∈ S, U i) (fun y => ∑ i ∈ S, A i y) from this _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa only [map_zero] using Uses.solid p 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Uses.poly (h : Uses z F) (P : RingC) :
    Uses ((P.map (ScalarJet.solid p)).eval z) (fun y => P.eval (F y)) := by
  induction P using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.map_C,eval_C]
    exact Uses.solid p c
  | add P Q ih ij =>
    simp only [Polynomial.map_add,eval_add]
    exact ih.add ij
  | monomial a n ih =>
    simp only [pow_succ,←mul_assoc,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_X]
    simpa only [Polynomial.map_mul,eval_mul] using ih.mul h

end Heat.Helmholtz.ScalarJet
