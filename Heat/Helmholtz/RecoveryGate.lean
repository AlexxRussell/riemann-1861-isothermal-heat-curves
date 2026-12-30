module

public import Heat.Helmholtz.RecoveryRead

@[expose] public section

/-! An explicit real third-order symbol test at a single point. -/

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

structure RowsHold (A B : Vec p) (R S : Cube) : Prop where
  first : ∀ i j, linear A R i j + linear B S i j = 0
  second : ∀ i, traced A R i + traced B S i = 0

theorem RowsHold.of_high (hf : Start V n f) (hg : Start V n g)
    (he : High (strand V n) 1 (walk A f + walk B g)) :
    RowsHold A B (cube V n f) (cube V n g) := by
  constructor
  · intro i j
    have hh := level_eq (V:=V) (n:=n) (lower_grad (lower_grad he.ordinary j) i)
    rw [grad_add,Pi.add_apply,grad_add,Pi.add_apply,map_add,hf.read,hg.read] at hh
    exact hh
  intro i
  have hh := level_eq (V:=V) (n:=n) (lower_grad he.trace i)
  rw [Line.lap_add,grad_add,Pi.add_apply,map_add,hf.read_lap,hg.read_lap] at hh
  linarith

structure Kernel (X : Model p) (R S : Cube) : Prop where
  first : Harmonic R
  last : Harmonic S
  square : RowsHold (Line.grad X.a) ((-X.U 0 0) • Line.grad X.b) R S
  mixed : RowsHold (Line.grad X.b) (Line.grad X.a - (2 * X.V 0 0) • Line.grad X.b) R S

def Injective (X : Model p) := ∀ R S, Kernel X R S → R = 0 ∧ S = 0

lemma Spatial.start (h : Spatial (strand V n) 2 X Y) (hx : System M X) (hy : System M Y)
    (hp : Spatial (prior V n) 3 X Y) : Start V n (Y.a-X.a) ∧ Start V n (Y.b-X.b) := by
  have hl (r s : ℝ) : const p r * Y.a + const p s * Y.b -
      (const p r * X.a + const p s * X.b) ∈ jet (strand V n) 2 := by
    convert (jet _ 2).add_mem ((jet _ 2).mul_mem_left (const p r) h.first)
      ((jet _ 2).mul_mem_left (const p s) h.last) using 1
    ring
  exact ⟨⟨h.first,hp.first, by rw [lap_sub,hx.lapA,hy.lapA]; exact hl _ _⟩,
    ⟨h.last,hp.last, by rw [lap_sub,hx.lapB,hy.lapB]; exact hl _ _⟩⟩

lemma Spatial.kernel (h : Spatial (strand V n) 2 X Y) (hx : System M X) (hy : System M Y)
    (hp : Spatial (prior V n) 3 X Y) (hL : Agreement (strand V n) 3 X Y) :
    Kernel X (cube V n (Y.a-X.a)) (cube V n (Y.b-X.b)) := by
  obtain ⟨ha,hb⟩ := h.start hx hy hp
  have hs := h.strong hx hy hL
  refine ⟨ha.harmonic,hb.harmonic,RowsHold.of_high ha hb ?_,RowsHold.of_high ha hb ?_⟩
  · convert hs.first using 1
    simp only [walk,smul_dotProduct,smul_eq_mul]
    ring
  convert hs.second using 1
  simp only [walk,sub_dotProduct,smul_dotProduct,smul_eq_mul]
  ring

theorem Spatial.recover (h : Spatial (strand V n) 2 X Y) (hx : System M X) (hy : System M Y)
    (hp : Spatial (prior V n) 3 X Y) (hL : Agreement (strand V n) 3 X Y) (hi : Injective X) :
    Spatial (strand V n) 3 X Y := by
  obtain ⟨ha,hb⟩ := h.start hx hy hp
  obtain ⟨hr,hs⟩ := hi _ _ (h.kernel hx hy hp hL)
  exact ⟨ha.unique hr,hb.unique hs⟩

end Heat.Helmholtz.Recovery
