module

public import Heat.Helmholtz.RayEigen

@[expose] public section

/-! Realize an arbitrary compatible probe on the highest spatial derivatives as a homogeneous polynomial. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

abbrev Path (n : ℕ) := Fin n → Fin 3
abbrev Tensor (n : ℕ) := Path n → ℝ

def slice (V : Tensor (n+1)) (i : Fin 3) : Tensor n := fun w => V (Fin.cons i w)

def packet (o : Point) : ∀ n, Tensor n → germs o
  | 0,V => Null.const o (V ![])
  | n+1,V => ((n:ℝ)+1)⁻¹ • ∑ i, delta o i * packet o n (slice V i)

lemma assemble (o : Point) (V : Tensor (n+1)) :
    (∑ i, delta o i * packet o n (slice V i)) = ((n:ℝ)+1) • packet o (n+1) V := by
  rw [packet,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

lemma packet_add (o : Point) (V W : Tensor n) :
    packet o n (V+W) = packet o n V + packet o n W := by
  induction n with
  | zero => simp [packet]
  | succ n ih =>
    have h (i : Fin 3) : slice (V+W) i = slice V i + slice W i := rfl
    simp only [packet,h,ih,mul_add,Finset.sum_add_distrib,smul_add]

lemma packet_zero (o : Point) (n : ℕ) : packet o n 0 = 0 := by
  induction n with
  | zero => simp [packet]
  | succ n ih =>
    have h (i : Fin 3) : slice (0 : Tensor (n+1)) i = 0 := rfl
    simp only [packet,h,ih,mul_zero,Finset.sum_const_zero,smul_zero]

lemma packet_value (o : Point) (V : Tensor (n+1)) :
    evaluate o (packet o (n+1) V) = 0 := by
  rw [packet,Line.scalar,map_mul,map_sum]
  have hz (i : Fin 3) : evaluate o (delta o i) = 0 := Line.zero_jet.mp (delta_zero o i)
  simp only [map_mul,hz,zero_mul,Finset.sum_const_zero,mul_zero]

def atWord : ∀ n, Batch p → Path n → Batch p
  | 0,f,_ => f
  | n+1,f,w => atWord n (d (w 0) f) (Fin.tail w)

lemma atWord_cons (i : Fin 3) (w : Path n) :
    atWord (n+1) f (Fin.cons i w) = atWord n (d i f) w := by
  simp only [atWord,Fin.cons_zero,Fin.tail_cons]

end Ray

end Heat.Helmholtz.Rational
