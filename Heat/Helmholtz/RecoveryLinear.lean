module

public import Heat.Helmholtz.RecoveryHigh

@[expose] public section

/-! The quadratic terms in the Gram equations have strictly higher order of contact. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

lemma product (hf : f ∈ jet I n) (hg : g ∈ jet I n) : f*g ∈ jet I (n+1) := by
  induction n generalizing f g with
  | zero =>
    refine at_succ.mpr ⟨(jet I _).mul_mem_left _ hg,fun x => ?_⟩
    rw [diff_mul]
    exact (jet I _).add_mem ((jet I _).mul_mem_left _ hg) ((jet I _).mul_mem_right _ hf)
  | succ n ih =>
    refine at_succ.mpr ⟨(jet I _).mul_mem_left _ hg,fun x => ?_⟩
    rw [diff_mul]
    exact (jet I _).add_mem (ih (lower hf x) (down hg)) (ih (down hf) (lower hg x))

lemma gram_linear (hf : f-a ∈ jet I (n+1)) (hg : g-b ∈ jet I (n+1)) :
    modI (jet I (n+1)) (Line.grad f ⬝ᵥ Line.grad g - Line.grad a ⬝ᵥ Line.grad b) =
    modI (jet I (n+1)) (walk (Line.grad a) (g-b) + walk (Line.grad b) (f-a)) := by
  apply same
  have he : Line.grad (f-a) ⬝ᵥ Line.grad (g-b) ∈ jet I (n+1) :=
    (jet I _).sum_mem fun i _ => product (lower_grad hf i) (lower_grad hg i)
  convert he using 1
  simp only [walk,grad_sub,sub_dotProduct,dotProduct_sub]
  rw [dotProduct_comm (Line.grad b),dotProduct_comm (Line.grad b)]
  ring

lemma principal (hf : f-a ∈ jet I (n+1)) (hg : g-b ∈ jet I (n+1))
    (ha : modI (jet I (n+1)) (Line.grad f ⬝ᵥ Line.grad f - Line.grad a ⬝ᵥ Line.grad a) =
      modI (jet I (n+1)) (u*(Line.grad g ⬝ᵥ Line.grad g - Line.grad b ⬝ᵥ Line.grad b)))
    (hm : modI (jet I (n+1)) (Line.grad f ⬝ᵥ Line.grad g - Line.grad a ⬝ᵥ Line.grad b) =
      modI (jet I (n+1)) (v*(Line.grad g ⬝ᵥ Line.grad g - Line.grad b ⬝ᵥ Line.grad b))) :
    Principal I (n+1) (Line.grad a) (Line.grad b) u v (f-a) (g-b) := by
  rw [gram_linear hf hf,map_mul,gram_linear hg hg,map_add,map_add] at ha
  rw [gram_linear hf hg,map_mul,gram_linear hg hg,map_add,map_add] at hm
  constructor
  · apply halve
    apply mem_of_zero
    simp only [map_mul,map_sub,map_ofNat]
    linear_combination ha
  apply mem_of_zero
  simp only [map_mul,map_sub,map_add,map_ofNat]
  linear_combination hm

lemma switching {c' u' t' : germs p} (hc : c'-c ∈ I) (hu : u'-u ∈ I) :
    modI I (c'+t'*u' - (c+t*u)) = modI I (u*(t'-t)) := by
  simp only [map_sub,map_add,map_mul,same hc,same hu]
  ring

end Heat.Helmholtz.Recovery
