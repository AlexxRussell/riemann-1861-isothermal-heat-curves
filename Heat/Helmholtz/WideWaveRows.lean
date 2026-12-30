module

public import Heat.Helmholtz.MixedWaveGlobal
public import Heat.Helmholtz.ConicTwo
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

/-! The two spatial equations impose five plus three independent conditions on a pair of sixth-order harmonic tensors. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}

abbrev Part (n : ℕ) := ↥(Polynomial.degreeLE ℂ n)
abbrev Inputs := Part 4 × Part 2
abbrev Tests := Part 12 × Part 12

lemma part_mem : P ∈ degreeLE ℂ n ↔ P.natDegree ≤ n := by
  rw [mem_degreeLE,natDegree_le_iff_degree_le]

lemma part_bound (P : Part n) : P.val.natDegree ≤ n := part_mem.mp P.property

lemma part_dim (n : ℕ) : finrank ℂ (Part n) = n+1 := by
  unfold Part
  rw [←degreeLT_succ_eq_degreeLE,(degreeLTEquiv ℂ (n+1)).finrank_eq]
  simp

lemma part_finite (n : ℕ) : FiniteDimensional ℂ (Part n) := by
  unfold Part
  rw [←degreeLT_succ_eq_degreeLE]
  exact FiniteDimensional.of_injective _ (degreeLTEquiv ℂ (n+1)).injective

structure Rows where
  a : RingC
  b : RingC
  c : RingC
  d : RingC
  ha : a.natDegree ≤ 8
  hb : b.natDegree ≤ 8
  hc : c.natDegree ≤ 10
  hd : d.natDegree ≤ 10

def det (R : Rows) := R.a*R.d - R.b*R.c

def rowMap (A B : RingC) (ha : A.natDegree ≤ 8) (hb : B.natDegree ≤ 10) :
    Inputs →ₗ[ℂ] Part 12 where
  toFun Z := ⟨Z.1.val*A+Z.2.val*B, part_mem.mpr (natDegree_add_le_of_degree_le
    (deg_mul (part_bound Z.1) ha) (deg_mul (part_bound Z.2) hb))⟩
  map_add' Z T := by
    apply Subtype.ext
    change (Z.1.val+T.1.val)*A+(Z.2.val+T.2.val)*B = (Z.1.val*A+Z.2.val*B)+(T.1.val*A+T.2.val*B)
    ring
  map_smul' t Z := by
    apply Subtype.ext
    change (t • Z.1.val)*A+(t • Z.2.val)*B = t • (Z.1.val*A+Z.2.val*B)
    rw [smul_mul_assoc,smul_mul_assoc,smul_add]

def expansion (R : Rows) : Inputs →ₗ[ℂ] Tests :=
  (rowMap _ _ R.ha R.hc).prod (rowMap _ _ R.hb R.hd)

variable {R : Rows}

lemma expansion_injective (h : det R ≠ 0) : Function.Injective (expansion R) := by
  intro Z W he
  have ha : Z.1.val*R.a+Z.2.val*R.c = W.1.val*R.a+W.2.val*R.c :=
    congrArg (fun T : Tests => T.1.val) he
  have hb : Z.1.val*R.b+Z.2.val*R.d = W.1.val*R.b+W.2.val*R.d :=
    congrArg (fun T : Tests => T.2.val) he
  refine Prod.ext (Subtype.ext (mul_right_cancel₀ h ?_)) (Subtype.ext (mul_right_cancel₀ h ?_))
  · unfold det
    linear_combination R.d*ha - R.c*hb
  unfold det
  linear_combination R.a*hb - R.b*ha

abbrev residual (R : Rows) := (LinearMap.range (expansion R)).dualAnnihilator

lemma residual_dim (h : det R ≠ 0) : finrank ℂ (residual R) = 18 := by
  let _ := part_finite 12
  let _ := part_finite 4
  let _ := part_finite 2
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (expansion R))
  rw [LinearMap.finrank_range_of_inj (expansion_injective h)] at he
  unfold Inputs Tests at he
  rw [Module.finrank_prod,Module.finrank_prod,part_dim,part_dim,part_dim] at he
  have he' : 8 + finrank ℂ (residual R) = 26 := he
  omega

end WideWave

end Heat.Helmholtz.Rational
