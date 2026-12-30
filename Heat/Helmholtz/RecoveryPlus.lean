module

public import Heat.Helmholtz.RecoveryDivergence

@[expose] public section

/-! The two linearized Gram equations and their Laplace traces hold to leading order. -/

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

lemma mixed_product (hf : f ∈ I) (hg : g ∈ jet I 1) : f*g ∈ jet I 2 := by
  apply at_succ.mpr
  refine ⟨(jet I 1).mul_mem_left _ hg,fun x => ?_⟩
  rw [diff_mul]
  exact (jet I 1).add_mem ((jet I 1).mul_mem_left _ hg)
    (product (at_zero.mpr hf) (lower hg x))

lemma square_product (hf : f ∈ jet I 1) (hg : g ∈ jet I 1) : f*g ∈ jet I 3 := by
  apply at_succ.mpr
  refine ⟨product hf hg,fun x => ?_⟩
  rw [diff_mul,mul_comm f]
  exact (jet I 2).add_mem (mixed_product (lower hf x) hg) (mixed_product (lower hg x) hf)

lemma high_of_third (h : f ∈ jet I 3) : High I 1 f := by
  refine ⟨down h,?_⟩
  rw [trace_sum]
  exact (jet I 1).sum_mem fun i _ => lower_grad (lower_grad h i) i

lemma high_square (hf : f ∈ jet I 2) (hg : g ∈ jet I 2) :
    High I 1 (Line.grad f ⬝ᵥ Line.grad g) :=
  high_of_third ((jet I 3).sum_mem fun i _ =>
    square_product (lower_grad hf i) (lower_grad hg i))

lemma high_gram (hf : f-a ∈ jet I 2) (hg : g-b ∈ jet I 2) :
    High I 1 (Line.grad f ⬝ᵥ Line.grad g - Line.grad a ⬝ᵥ Line.grad b -
      (walk (Line.grad a) (g-b) + walk (Line.grad b) (f-a))) := by
  convert high_square hf hg using 1
  simp only [walk,grad_sub,sub_dotProduct,dotProduct_sub]
  rw [dotProduct_comm (Line.grad b),dotProduct_comm (Line.grad b)]
  ring

lemma High.affine {c' u' t' : germs p} (hc : High I 1 (c'-c)) (hu : High I 1 (u'-u))
    (h : High I 1 (t'-t-f)) : High I 1 (c'+t'*u'-(c+t*u)-u*f) := by
  convert (hc.add (hu.mul t')).add (h.mul u) using 1
  ring

lemma High.half (h : High I 1 (f+f)) : High I 1 f := by
  have hh := h.trace
  rw [Line.lap_add,←two_mul] at hh
  exact ⟨halve (by rw [two_mul]; exact h.ordinary),halve hh⟩

structure Strong (I : Ideal (germs p)) (A B : Vec p) (u v f g : germs p) : Prop where
  first : High I 1 (walk A f - u*walk B g)
  second : High I 1 (walk A g + walk B f - 2*v*walk B g)

lemma Spatial.strong (h : Spatial I 2 X Y) (hx : System M X) (hy : System M Y)
    (hL : Agreement I 3 X Y) :
    Strong I (Line.grad X.a) (Line.grad X.b) (X.U 0 0) (X.V 0 0) (Y.a-X.a) (Y.b-X.b) := by
  have h₀ := high_gram h.last h.last
  rw [hx.frame.last,hy.frame.last] at h₀
  have he := h.traced hx hy hx.trackC hy.trackC hL.first
  have hi := h.traced hx hy hx.trackU hy.trackU hL.slope
  have hj := h.traced hx hy hx.trackD hy.trackD hL.mixed
  have hk := h.traced hx hy hx.trackV hy.trackV hL.cross
  have hr := high_gram h.first h.first
  have hs := high_gram h.first h.last
  rw [hx.frame.first,hy.frame.first] at hr
  rw [hx.frame.mixed,hy.frame.mixed] at hs
  constructor
  · apply High.half
    convert (he.affine hi h₀).sub hr using 1
    ring
  convert (hj.affine hk h₀).sub hs using 1
  ring

end Heat.Helmholtz.Recovery
