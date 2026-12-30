module

public import Heat.Helmholtz.WitnessPowerPlane

@[expose] public section

/-! Compute the two varying Gram entries and their derivatives on the symmetry plane. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

variable {k : ℕ} {F P Q T : Scalar}

variable {d : Data}


open Data

lemma left_speed (k : ℕ) (F : Scalar) (p) (hp : p ∈ plane) :
    Flows.gram A (B k F) p 0 = E 2 p := by
  change p 1 = 0 at hp
  rw [Flows.gram,Flows.Cubic.dA.grad]
  simp [Flows.Cubic.A,E,dot₃,hp,pow_two]

lemma Profile.right_speed (h : Profile k F P Q T) (hd : Tracks d k F P Q T)
    (p) (hp : p ∈ plane) : Flows.gram A (B k F) p 2 = E k p^2 * (d.u p^2+d.v p^2) := by
  obtain ⟨hu,hq,hv⟩ := hd.restrict p hp
  rw [Flows.gram,h.gradient_B,hu,hq,hv]
  simp [dot₃]
  ring

lemma alongE (k : ℕ) : Along d.W (E k) (fun p => k * E k p * d.v p) := by
  have ha (p : Point) := Reg.eigen_analytic isOpen_univ ((E_mode k).onSet _) p (mem_univ _)
  refine ⟨ha,fun p => ?_⟩
  rw [D_grad _ (ha p),(E_partials k).grad]
  simp [W]

lemma first_left : Along d.W (E 2) (fun p => 2 * E 2 p * d.v p) := by
  simpa using (alongE (d:=d) 2)

lemma Tracks.first_right (hd : Tracks d k F P Q T) :
    Along d.W (fun p => E k p^2 * (d.u p^2 + d.v p^2)) (fun p => 2 * E k p^2 * d.J k p) := by
  apply ((alongE k).sq.mul (hd.du.sq.add hd.dv.sq)).change
  intro p
  rw [M,N,J,Data.s]
  ring

lemma Tracks.alongJ (hd : Tracks d k F P Q T) :
    Along d.W (d.J k) (d.WJ k) := by
  apply ((((hd.dv.pow 3).times k).add ((hd.du.mul hd.dv).mul hd.ds)).add
    ((hd.dv.sq.sub hd.du.sq).mul hd.dl)).change
  intro p
  norm_num [WJ]
  ring

end Power

end Heat.Helmholtz.Witness
