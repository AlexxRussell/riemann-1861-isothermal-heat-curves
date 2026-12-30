module

public import Heat.Flows.WaveAmplitude
public import Heat.Flows.Modes

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frequencies
open Snapshot Heat.Helmholtz FiniteHeat Fixed EqualMetric Polynomial

variable {B : Set Point} {I : Set ℝ} {a b f : Scalar} {x y d w : Point}
    {E : Point → Point → Prop} {ho : IsOpen B} {μ : ℝ}

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : Submodule ℤ V} {ι : Type*} [Fintype ι]

/-- Pullback of a label covector to a Euclidean wavevector. -/
def waveVector (M : Point →ₗ[ℝ] V) (k : V →ₗ[ℝ] ℝ) : Point :=
  (dotProductEquiv ℝ (Fin 3)).symm (k.comp M)

lemma waveVector_dot (M : Point →ₗ[ℝ] V) (k : V →ₗ[ℝ] ℝ) (x : Point) :
    waveVector M k ⬝ᵥ x = k (M x) :=
  LinearMap.congr_fun ((dotProductEquiv ℝ (Fin 3)).apply_symm_apply (k.comp M)) x

/-- Finite lists of representatives modulo periods. Identifying
two points permutes the two lists modulo the same period group. -/
structure Images (B : Set Point) (E : Point → Point → Prop) (ι : Type*)
    (L : Submodule ℤ V) where
  lin : ι → Point →ₗ[ℝ] V
  offset : ι → V
  common : ∀ (k : V →ₗ[ℝ] ℝ) i j,
    waveVector (lin i) k ⬝ᵥ waveVector (lin i) k =
      waveVector (lin j) k ⬝ᵥ waveVector (lin j) k
  perm : ∀ x ∈ B, ∀ y ∈ B, E x y → ∃ e : ι ≃ ι,
    ∀ i, lin i x + offset i - (lin (e i) y + offset (e i)) ∈ L

namespace Images

variable (S : Images B E ι L) (k : dual L)

def position (x : Point) (i : ι) : V := S.lin i x + S.offset i
def velocity (d : Point) (i : ι) : V := S.lin i d
def energy (i : ι) : ℝ :=
  -(waveVector (S.lin i) k.val ⬝ᵥ waveVector (S.lin i) k.val)
def angle (i : ι) : Scalar := plane (waveVector (S.lin i) k.val) (k.val (S.offset i))

omit [Fintype ι] in
lemma angle_eq (i : ι) (x : Point) : S.angle k i x = k.val (S.position x i) := by
  rw [angle,plane,waveVector_dot,position,map_add]

def average (F : ℝ → ℝ) : Scalar := fun x => ∑ i, F (S.angle k i x)

theorem basic {F : ℝ → ℝ} (h : ∀ t (n : ℤ), F (t + (n:ℝ)*(2*π)) = F t) :
    descends B E (S.average k F) := by
  intro x hx y hy he
  obtain ⟨e,hp⟩ := S.perm x hx y hy he
  unfold average
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  obtain ⟨n,hn⟩ := k.property _ (hp i)
  rw [map_sub] at hn
  rw [angle_eq,angle_eq,position,position,sub_eq_iff_eq_add'.mp hn,h]

theorem eigen_average {F : ℝ → ℝ}
    (h : ∀ v c, Eigen (F ∘ plane v c) (-(v ⬝ᵥ v))) (i : ι) :
    Eigen (S.average k F) (S.energy k i) := by
  have hs (j : ι) : Eigen (F ∘ S.angle k j) (S.energy k i) := by
    rw [energy,←S.common _ j i]
    exact h _ _
  refine ⟨ContDiff.sum (s := Finset.univ) (f := fun j => F ∘ S.angle k j)
    (fun j _ => (hs j).1),fun x => ?_⟩
  have hh := lap_sum (f := fun j => F ∘ S.angle k j) (fun j => (hs j).1) (fun _ => 1) x
  simp only [one_mul,(fun j => (hs j).2 x),←Finset.mul_sum] at hh
  exact hh

end Images

end Frequencies
end Heat.Flows
