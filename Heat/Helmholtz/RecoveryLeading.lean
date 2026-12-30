module

public import Heat.Helmholtz.RecoverySpan

@[expose] public section

/-! Differentiation of the Gram relations leaves only their highest-order parts in the leading quotient. -/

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


abbrev modI (I : Ideal (germs p)) := Ideal.Quotient.mk I

lemma zero_of_mem (h : f ∈ I) : modI I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h

lemma mem_of_zero (h : modI I f = 0) : f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h

lemma grad_zero (hf : f ∈ jet I 1) (A : Vec p) : modI I (walk A f) = 0 :=
  zero_of_mem (lower_walk hf A)

lemma leading_walk (hf : f ∈ jet I 1) (X A : Vec p) :
    modI I (walk X (walk A f)) = modI I (H f X A) := by
  change modI I (walk X (A ⬝ᵥ Line.grad f)) = _
  rw [Umbilic.walk_dot,map_add,zero_of_mem (I := I) (dot_mem (Umbilic.transport X A) (lower_grad hf)),zero_add,
    dotProduct_comm A]
  rfl

lemma leading_product (hf : f ∈ jet I 1) (X A : Vec p) (c : germs p) :
    modI I (walk X (c*walk A f)) = modI I (c*H f X A) := by
  rw [walk_mul,map_add,map_mul,grad_zero hf,mul_zero,zero_add,map_mul,leading_walk hf,map_mul]

structure Principal (I : Ideal (germs p)) (n : ℕ) (A B : Vec p) (u v f g : germs p) : Prop where
  first : walk A f - u*walk B g ∈ jet I n
  second : walk A g + walk B f - 2*v*walk B g ∈ jet I n

lemma Principal.first_row (hh : Principal I 1 A B u v f g)
    (hf : f ∈ jet I 1) (hg : g ∈ jet I 1) (X : Vec p) :
    modI I (H f X A) - modI I u * modI I (H g X B) = 0 := by
  have h := grad_zero hh.first X
  rwa [walk_sub,map_sub,leading_walk hf,leading_product hg,map_mul] at h

lemma Principal.second_row (hh : Principal I 1 A B u v f g)
    (hf : f ∈ jet I 1) (hg : g ∈ jet I 1) (X : Vec p) :
    modI I (H g X A) + modI I (H f X B) - 2*modI I v * modI I (H g X B) = 0 := by
  have h := grad_zero hh.second X
  rwa [walk_sub,walk_add,map_sub,map_add,leading_walk hg,leading_walk hf,
    leading_product hg,map_mul,map_mul,map_ofNat] at h

lemma Frame.trace (h : Frame A B c d u v t) (hs : Stable I (A ⨯₃ B))
    (hf : f ∈ jet I 1) (hh : Line.lap f ∈ I) :
    modI I t * modI I (H f A A) -
      2*(modI I d + modI I t * modI I v)*modI I (H f A B) +
      (modI I c + modI I t * modI I u)*modI I (H f B B) = 0 := by
  have he := congrArg (modI I) (metric_trace f A B)
  simpa only [h.last,h.mixed,h.first,map_sub,map_add,map_mul,map_ofNat,zero_of_mem hh,
    zero_of_mem (hs.vertical hf (A ⨯₃ B)),mul_zero,sub_zero] using he

lemma Frame.second (h : Frame A B c d u v t) (hs : Stable I (A ⨯₃ B))
    (hf : f ∈ jet I 1) (hg : g ∈ jet I 1)
    (hl : Line.lap f ∈ I) (hk : Line.lap g ∈ I)
    (hh : Principal I 1 A B u v f g) :
    f ∈ jet I 2 ∧ g ∈ jet I 2 := by
  have hr : IsUnit ((modI I c)^2 - 4*modI I c*modI I d*modI I v +
      4*(modI I d)^2*modI I u) := by
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat] using h.resultant.map (modI I)
  have hf' := hh.first_row hf hg B
  have hg' := hh.second_row hf hg B
  rw [H_symm f B A] at hf'
  rw [H_symm g B A] at hg'
  obtain ⟨x,y,z,r,s,w⟩ := horizontal hr (h.trace hs hf hl) (h.trace hs hg hk)
    (hh.first_row hf hg A) hf' (hh.second_row hf hg A) hg'
  exact ⟨hs.fills hf h.regular (mem_of_zero x) (mem_of_zero y) (mem_of_zero z),
    hs.fills hg h.regular (mem_of_zero r) (mem_of_zero s) (mem_of_zero w)⟩

end Heat.Helmholtz.Recovery
