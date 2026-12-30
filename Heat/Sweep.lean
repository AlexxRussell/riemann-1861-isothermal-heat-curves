module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# A linear generator for a kernel

Feed the columns of a linear map to the elimination procedure one by one.
A separating family of output coordinates supplies pivots. Earlier columns
already in the kernel stay there. No choice of a basis of the kernel is needed.
-/

noncomputable section
namespace Heat

variable {E Y I : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup Y] [Module ℝ Y]

/-- Output coordinates in which every nonzero column has a pivot. -/
structure Coordinates (Y I : Type) [AddCommGroup Y] [Module ℝ Y] where
  read : I → Y →ₗ[ℝ] ℝ
  separates : ∀ y, y ≠ 0 → ∃ i, read i y ≠ 0

variable (L : E →ₗ[ℝ] Y) (C : Coordinates Y I)

/-- Eliminate the current column. If it already satisfies the equations,
leave the entire parameter space alone. -/
def sweepStep (v : E) : E →ₗ[ℝ] E := by
  classical
  exact if hv : L v = 0 then LinearMap.id else
    let f := (C.read (C.separates (L v) hv).choose).comp L
    LinearMap.id - f.smulRight ((f v)⁻¹ • v)

theorem sweepStep_fixed (v x : E) (hx : L x = 0) : sweepStep L C v x = x := by
  classical
  unfold sweepStep
  split
  · rfl
  · simp [hx]

theorem sweepStep_column (v : E) : L (sweepStep L C v v) = 0 := by
  classical
  unfold sweepStep
  split
  · exact ‹L v = 0›
  · rename_i hv
    let f := (C.read (C.separates (L v) hv).choose).comp L
    have hfv : f v ≠ 0 := (C.separates (L v) hv).choose_spec
    change L (v - f v • ((f v)⁻¹ • v)) = 0
    rw [smul_smul, mul_inv_cancel₀ hfv, one_smul, sub_self, map_zero]

/-- Process from the tail, so that the next column is its image under
the elimination steps already performed. -/
def sweep : List E → E →ₗ[ℝ] E
  | [] => LinearMap.id
  | v :: vs =>
    let S := sweep vs
    (sweepStep L C (S v)).comp S

theorem sweep_fixed (vs : List E) (x : E) (hx : L x = 0) : sweep L C vs x = x := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [sweep, LinearMap.comp_apply, ih, sweepStep_fixed _ _ _ _ hx]

theorem sweep_column (vs : List E) (v : E) (hv : v ∈ vs) :
    L (sweep L C vs v) = 0 := by
  induction vs with
  | nil => simp at hv
  | cons w ws ih =>
    rw [sweep, LinearMap.comp_apply]
    rcases List.mem_cons.mp hv with h | h
    · subst w
      exact sweepStep_column L C _
    · rw [sweepStep_fixed L C _ _ (ih h)]
      exact ih h

theorem sweep_zero (vs : List E) (hs : Submodule.span ℝ {v | v ∈ vs} = ⊤) (x : E) :
    L (sweep L C vs x) = 0 := by
  have h : Submodule.span ℝ {v | v ∈ vs} ≤ LinearMap.ker (L.comp (sweep L C vs)) :=
    Submodule.span_le.mpr fun v hv => sweep_column L C vs v hv
  exact h (show x ∈ Submodule.span ℝ {v | v ∈ vs} by rw [hs]; trivial)

/-- Any fixed list spanning the input space works. -/
theorem spanning [Module.Finite ℝ E] : ∃ vs : List E, Submodule.span ℝ {v | v ∈ vs} = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := ℝ) (M := E))
  exact ⟨s.toList, by simpa using hs⟩

def columns (E : Type) [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] : List E :=
  (spanning (E := E)).choose

def generate [Module.Finite ℝ E] : E →ₗ[ℝ] E := sweep L C (columns E)

theorem generate_zero [Module.Finite ℝ E] (x : E) : L (generate L C x) = 0 :=
  sweep_zero L C (columns E) (spanning (E := E)).choose_spec x

theorem generate_fixed [Module.Finite ℝ E] {x : E} (hx : L x = 0) : generate L C x = x :=
  sweep_fixed L C (columns E) x hx

end Heat
