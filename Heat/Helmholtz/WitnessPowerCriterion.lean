module

public import Heat.Helmholtz.WitnessPowerCurve

@[expose] public section

/-! Cancel the two exponential factors. A single nonzero polynomial minor suffices. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

variable {k : ℕ} {F P Q T : Scalar}

variable {d : Data}


lemma Tracks.second_left (hd : Tracks d k F P Q T) :
    Along d.W (fun p => 2 * E 2 p * d.v p)
      (fun p => 2 * E 2 p * (2*d.v p^2 + d.N p)) :=
  ((first_left.times 2).mul hd.dv).change fun _ => by ring

lemma Tracks.second_right (hd : Tracks d k F P Q T) :
    Along d.W (fun p => 2 * E k p^2 * d.J k p)
      (fun p => 2 * E k p^2 * (2*k*d.v p*d.J k p + d.WJ k p)) :=
  (((alongE k).sq.times 2).mul hd.alongJ).change fun _ => by ring

lemma Tracks.curved (hd : Tracks d k F P Q T) (h : Profile k F P Q T)
    (hp : p ∈ plane) (hh : d.minor k p ≠ 0) : wedge A (B k F) p ≠ 0 := by
  apply (h.slice hd).curved hp (E_ne _ _) (left_speed k F) (h.right_speed hd)
    first_left hd.first_right hd.second_left hd.second_right
  intro hz
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0)
    (E_ne 2 p)) (pow_ne_zero 2 (E_ne k p))) hh
  rw [Data.minor]
  linear_combination hz

def Complete (k : ℕ) (F : Scalar) (μ ν : ℝ) : Prop :=
  Family A (B k F) (C k F) 1 μ ν ∧
  ∀ V : Set Point, V.Nonempty → Branch.HasInverse V A (B k F) (C k F) ∧
    (IsOpen V → Active V A (B k F) → Hol.Cube.NoQuadric V A (B k F) (C k F))

theorem Tracks.complete (hd : Tracks d k F P Q T) (h : Profile k F P Q T)
    (hv : ∃ p ∈ plane, d.minor k p ≠ 0) : Complete k F ((k:ℝ)^2) ((k+1:ℝ)^2) := by
  obtain ⟨p,hp,hh⟩ := hv
  refine ⟨h.family ⟨p,hd.curved h hp hh⟩,fun _ hu => ⟨h.branch hu,?_⟩⟩
  rintro ho ⟨q,hq,hr⟩
  exact h.nonquadric ho hq hr

end Power

end Heat.Helmholtz.Witness
