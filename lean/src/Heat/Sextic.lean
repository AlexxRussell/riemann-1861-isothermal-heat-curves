import Heat.Sweep
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A finite parametrization of isothermal sextics

Use a free quartic p and a free pair (v,c) of a sextic and a scalar.
The generator eliminates columns of a linear system on this pair.
Its range, as p and the pair vary, is exactly the answer to Question 9.4.
-/

noncomputable section
namespace Heat
open MvPolynomial

abbrev Point := Fin 3 → ℝ
abbrev Poly := MvPolynomial (Fin 3) ℝ
abbrev Form (n : ℕ) := ↥(homogeneousSubmodule (Fin 3) ℝ n)
abbrev Input := Form 6 × ℝ
abbrev Index := Fin 3 →₀ ℕ

instance finiteForm (n : ℕ) : Module.Finite ℝ (Form n) :=
  Module.Finite.of_fg (homogeneousSubmodule_fg (Fin 3) ℝ n)

def lap (v : Poly) : Poly :=
  pderiv 0 (pderiv 0 v) + pderiv 1 (pderiv 1 v) + pderiv 2 (pderiv 2 v)

def grad (v : Poly) (x : Point) : Point := fun i => eval x (pderiv i v)

/-- The geometric condition uses the three actual gradients at each point.
There is no assumption that the first two are independent. -/
def stays (v : Poly) : Prop :=
  ∀ x : Point, ¬LinearIndependent ℝ ![grad v x, grad (lap v) x, grad (lap (lap v)) x]

theorem lap_homogeneous {v : Poly} {n : ℕ} (h : v.IsHomogeneous n) :
    (lap v).IsHomogeneous (n-1-1) :=
  (h.pderiv.pderiv.add h.pderiv.pderiv).add h.pderiv.pderiv

theorem lap_add (v w : Poly) : lap (v+w) = lap v + lap w := by
  simp only [lap, map_add]
  abel

theorem lap_smul (c : ℝ) (v : Poly) : lap (c • v) = c • lap v := by
  simp only [lap, Derivation.map_smul, smul_add]

/-- Cofactor expansion of the polynomial Jacobian, linear in v. -/
def jac (v p q : Poly) : Poly :=
  pderiv 0 v * (pderiv 1 p * pderiv 2 q - pderiv 2 p * pderiv 1 q) +
  pderiv 1 v * (pderiv 2 p * pderiv 0 q - pderiv 0 p * pderiv 2 q) +
  pderiv 2 v * (pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q)

theorem jac_add (v w p q : Poly) : jac (v+w) p q = jac v p q + jac w p q := by
  simp only [jac, map_add, add_mul]
  abel

theorem jac_smul (c : ℝ) (v p q : Poly) : jac (c • v) p q = c • jac v p q := by
  simp only [jac, Derivation.map_smul, smul_add, smul_mul_assoc]

theorem jac_pair (c : ℝ) (v p q : Poly) :
    jac v (c • p) (c • q) = c • c • jac v p q := by
  simp only [jac, Derivation.map_smul, smul_add, ← smul_sub, smul_mul_assoc, mul_smul_comm]

theorem jac_eval (v p q : Poly) (x : Point) :
    eval x (jac v p q) = (Matrix.of ![grad v x, grad p x, grad q x]).det := by
  rw [Matrix.det_fin_three]
  simp [jac, grad]
  ring

theorem stays_iff (v : Poly) : stays v ↔ jac v (lap v) (lap (lap v)) = 0 := by
  unfold stays
  rw [MvPolynomial.funext_iff]
  apply forall_congr'
  intro x
  rw [map_zero, jac_eval]
  let A := Matrix.of ![grad v x, grad (lap v) x, grad (lap (lap v)) x]
  change (¬LinearIndependent ℝ A.row) ↔ A.det = 0
  rw [Matrix.linearIndependent_row_iff, Matrix.nonsingular_iff_det_ne_zero, not_ne_iff]

def constraints (p : Poly) : Input →ₗ[ℝ] (Poly × Poly) where
  toFun z := (lap z.1.val - z.2 • p, jac z.1.val p (lap p))
  map_add' a b := by
    apply Prod.ext
    · change lap (a.1.val+b.1.val) - (a.2+b.2) • p =
        (lap a.1.val - a.2 • p) + (lap b.1.val - b.2 • p)
      rw [lap_add, add_smul]
      abel
    · exact jac_add _ _ _ _
  map_smul' c a := by
    apply Prod.ext
    · change lap (c • a.1.val) - (c • a.2) • p = c • (lap a.1.val - a.2 • p)
      rw [lap_smul, smul_sub, smul_assoc]
    · exact jac_smul _ _ _ _

/-- Every nonzero polynomial pair has a nonzero coefficient. -/
def coordinates : Coordinates (Poly × Poly) (Index ⊕ Index) where
  read := Sum.elim (fun m => (lcoeff ℝ m).comp (LinearMap.fst ℝ Poly Poly))
                   (fun m => (lcoeff ℝ m).comp (LinearMap.snd ℝ Poly Poly))
  separates := by
    intro y hy
    by_contra! h
    apply hy
    apply Prod.ext
    · apply MvPolynomial.ext
      intro m
      change coeff m y.1 = coeff m (0 : Poly)
      rw [coeff_zero]
      exact h (Sum.inl m)
    · apply MvPolynomial.ext
      intro m
      change coeff m y.2 = coeff m (0 : Poly)
      rw [coeff_zero]
      exact h (Sum.inr m)

/-- Both arguments are unrestricted within their stated degrees. -/
def sextic (p : Form 4) (z : Input) : Poly :=
  (generate (constraints p.val) coordinates z).1.val

theorem output_sound (p : Form 4) (z : Input) : stays (sextic p z) := by
  let w := generate (constraints p.val) coordinates z
  have h : constraints p.val w = 0 := generate_zero (constraints p.val) coordinates z
  have hl : lap w.1.val - w.2 • p.val = 0 := congrArg Prod.fst h
  have hj : jac w.1.val p.val (lap p.val) = 0 := congrArg Prod.snd h
  change stays w.1.val
  rw [stays_iff, sub_eq_zero.mp hl, lap_smul, jac_pair, hj, smul_zero, smul_zero]

theorem output_complete (v : Poly) (hv : v.IsHomogeneous 6) (h : stays v) :
    ∃ (p : Form 4) (z : Input), v = sextic p z := by
  let p : Form 4 := ⟨lap v, lap_homogeneous hv⟩
  let z : Input := (⟨v, hv⟩, 1)
  have he : constraints p.val z = 0 := by
    apply Prod.ext
    · change lap v - (1 : ℝ) • lap v = 0
      rw [one_smul, sub_self]
    · exact (stays_iff v).mp h
  refine ⟨p, z, ?_⟩
  unfold sextic
  rw [generate_fixed _ _ he]

/-- A surjective parametrization of precisely the requested real locus. -/
theorem classification (v : Poly) :
    (v.IsHomogeneous 6 ∧ ∀ x : Point,
      ¬LinearIndependent ℝ ![grad v x, grad (lap v) x, grad (lap (lap v)) x]) ↔
    ∃ (p : Form 4) (z : Input), v = sextic p z := by
  constructor
  · rintro ⟨hv, h⟩
    exact output_complete v hv h
  · rintro ⟨p, z, rfl⟩
    exact ⟨(generate (constraints p.val) coordinates z).1.property, output_sound p z⟩

end Heat
