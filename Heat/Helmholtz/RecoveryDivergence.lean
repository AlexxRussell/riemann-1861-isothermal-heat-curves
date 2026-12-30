module

public import Heat.Helmholtz.RecoveryStep

@[expose] public section

/-! The Laplace trace of the pullback of a basic function at order three has no new spatial derivatives. -/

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

variable {F G K L : Rows p}

variable {M : Law} {X Y : Model p}

def div (A : Vec p) := ∑ i, Line.grad (A i) i

lemma div_add (A B : Vec p) : div (A+B) = div A + div B := by
  simp only [div,Pi.add_apply,grad_add,Finset.sum_add_distrib]

lemma div_sub (A B : Vec p) : div (A-B) = div A - div B := by
  simp only [div,Pi.sub_apply,grad_sub,Finset.sum_sub_distrib]

lemma div_smul (f : germs p) (A : Vec p) :
    div (f • A) = A ⬝ᵥ Line.grad f + f * div A := by
  simp only [div,Pi.smul_apply,smul_eq_mul,grad_mul,Pi.add_apply,
    dotProduct,Finset.sum_add_distrib,Finset.mul_sum]

lemma div_gradient (f : germs p) : div (Line.grad f) = Line.lap f := (trace_sum _).symm

lemma div_mem (h : ∀ i, A i ∈ jet I (n+1)) : div A ∈ jet I n :=
  (jet I n).sum_mem fun i _ => lower_grad (h i) i

lemma div_basic (hf : High I (n+1) f) (g : germs p) : div (g • Line.grad f) ∈ jet I (n+1) := by
  rw [div_smul,div_gradient,dotProduct_comm]
  exact (jet I _).add_mem (dot_mem _ (lower_grad hf.ordinary))
    ((jet I _).mul_mem_left _ hf.trace)

lemma High.div (hf : f ∈ jet I (n+2)) (hg : High I (n+1) g) (hh : High I (n+1) h)
    (u v : germs p) (he : ∀ i, (Line.grad f - (u • Line.grad g + v • Line.grad h)) i ∈ jet I (n+2)) :
    High I (n+1) f := by
  have hk := div_mem he
  rw [div_sub,div_add,div_gradient] at hk
  refine ⟨hf,?_⟩
  simpa using (jet I _).add_mem hk ((jet I _).add_mem (div_basic hg u) (div_basic hh v))

lemma Spatial.traced (h : Spatial I 2 X Y) (hx : System M X) (hy : System M Y)
    (hf : Tracks X.a X.b F) (hg : Tracks Y.a Y.b G)
    (he : Coeff I 3 (G-F)) : High I 1 (G 0 0-F 0 0) := by
  obtain ⟨ha,hb⟩ := h.high hx hy
  have hh := (hf.compare hg h.first h.last).depth (he.le (by decide))
  have hh₁ : G 1 0-F 1 0 ∈ jet I 2 := by
    exact ((Tracks.compare (F:=shift 1 0 F) (G:=shift 1 0 G)
      (by intro i j l; simpa [shift] using hf (i+1) j l)
      (by intro i j l; simpa [shift] using hg (i+1) j l)
      h.first h.last).depth (fun i j hij => he (i+1) j (by omega))).value
  have hh₂ : G 0 1-F 0 1 ∈ jet I 2 :=
    ((Tracks.compare (F:=shift 0 1 F) (G:=shift 0 1 G)
      (by intro i j l; simpa [shift] using hf i (j+1) l)
      (by intro i j l; simpa [shift] using hg i (j+1) l)
      h.first h.last).depth (fun i j hij => he i (j+1) (by omega))).value
  apply High.div hh.value ha hb (G 1 0) (G 0 1)
  intro i
  simp only [grad_sub,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hg 0 0,hf 0 0,Nat.reduceAdd]
  convert (jet I 2).add_mem ((jet I 2).mul_mem_right (Line.grad X.a i) hh₁)
    ((jet I 2).mul_mem_right (Line.grad X.b i) hh₂) using 1
  ring

end Heat.Helmholtz.Recovery
