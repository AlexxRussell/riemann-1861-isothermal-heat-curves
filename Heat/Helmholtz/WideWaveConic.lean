module

public import Heat.Helmholtz.WideWaveBudget
public import Heat.Helmholtz.ConicVector

@[expose] public section

/-! Evaluate the principal determinant at an arbitrary isotropic direction, including the point at infinity. -/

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
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}

lemma spot_linear (s : Option ℂ) (A : Fin 3 → germs p) :
    spot s 2 (linear A) = alongC (direction s) 0 A := by
  rw [linear,map_sum,alongC]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spot_mul s (show (scalar (A i)).natDegree ≤ 0 by simp [scalar]) (coord_degree i),
    scalar,Conic.spot_C]
  rfl

lemma spot_code (s : Option ℂ) (A : Fin 3 → germs p) :
    spot s 4 (coded A).snd = alongC (direction s) 1 A := by
  rw [coded_snd,map_sum,alongC]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spot_mul s (linear_bound _) (coord_degree i),spot_linear,←Conic.J_succ]
  rfl

def response (w : Direction) (A B : Fin 3 → germs p) :=
  alongC w 0 A * alongC w 1 B - alongC w 0 B * alongC w 1 A

lemma spot_cubic (s : Option ℂ) (A B : Fin 3 → germs p) :
    spot s 6 (cubic A B) = response (direction s) A B := by
  rw [cubic,coded_fst,coded_fst,map_sub,spot_mul s (linear_bound A) (coded_bound B),
    spot_mul s (linear_bound B) (coded_bound A),spot_linear,spot_linear,
    spot_code,spot_code,response]

lemma scale (c : ℂ) (w : Direction) (k : ℕ) (A : Fin 3 → germs p) :
    alongC (c • w) k A = c^(k+1) * alongC w k A := by
  simp only [alongC,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Conic.J_scale,pow_succ]
  ring

lemma cubic_ne {w : Direction} (hw : Isotropic w) (hh : response w A B ≠ 0) :
    cubic A B ≠ 0 := by
  obtain ⟨s,c,_,rfl⟩ := hw.chart
  have he : response (c • direction s) A B = c^3 * spot s 6 (cubic A B) := by
    rw [spot_cubic,response,response,scale,scale,scale,scale]
    ring
  intro hz
  exact hh (by rw [he,hz,map_zero,mul_zero])

end WideWave

end Heat.Helmholtz.Rational
