module

public import Heat.Helmholtz.RecoveryGate

@[expose] public section

/-! All vertical orders are determined by the second spatial jet and the fourth label jet. -/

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

lemma upgrade (h : f ∈ jet (strand V n) (k+1)) : f ∈ jet (strand V (n+1)) k := by
  induction k generalizing f with
  | zero => exact strand_succ.mpr ⟨down h,lower_walk h V⟩
  | succ k ih => exact at_succ.mpr ⟨ih (down h),fun w => ih (lower h w)⟩

lemma empty (V : Vec p) (f : germs p) (k : ℕ) : f ∈ jet (prior V 0) k := by
  induction k generalizing f with
  | zero => exact Submodule.mem_top
  | succ k ih => exact at_succ.mpr ⟨ih _,fun _ => ih _⟩

lemma Agreement.upgrade (h : Agreement (strand X.field n) k X Y)
    (hx : System M X) (hy : System M Y) (hs : Spatial (strand X.field n) 3 X Y) :
    Agreement (strand X.field (n+1)) k X Y := by
  have hh {F G} (hf : Tracks X.a X.b F) (hg : Tracks Y.a Y.b G)
      (he : Coeff (strand X.field n) k (G-F)) :
      Coeff (strand X.field (n+1)) k (G-F) :=
    fun i j hij => strand_succ.mpr ⟨he i j hij,hs.basic hf hg i j⟩
  exact ⟨hh hx.trackC hy.trackC h.first,hh hx.trackD hy.trackD h.mixed,
    hh hx.trackU hy.trackU h.slope,hh hx.trackV hy.trackV h.cross⟩

/-- One can obtain third-order agreement on a stratum by adding its own differentiated
identities to the symbol test. -/
def Raises (X Y : Model p) :=
  ∀ {V : Vec p} {n : ℕ}, Spatial (strand V n) 2 X Y → Spatial (prior V n) 3 X Y →
    Agreement (strand V n) 3 X Y → Spatial (strand V n) 3 X Y

lemma Injective.raises (hi : Injective X) (hx : System M X) (hy : System M Y) :
    Raises X Y :=
  fun {_ _} h h₀ hL => h.recover hx hy h₀ hL hi

lemma along (hx : System M X) (hy : System M Y) (hi : Raises X Y)
    (hs : Spatial (vanish p 0) 2 X Y) (hL : Agreement (vanish p 0) 4 X Y) (k : ℕ) :
    Spatial (strand X.field k) 3 X Y ∧ Agreement (strand X.field k) 4 X Y := by
  induction k with
  | zero =>
    have h₀ : Spatial (prior X.field 0) 3 X Y := ⟨empty _ _ _,empty _ _ _⟩
    exact ⟨hi (V:=X.field) (n:=0) hs h₀ (hL.le (by decide)),hL⟩
  | succ k ih =>
    have hf : Spatial (strand X.field (k+1)) 2 X Y :=
      ⟨upgrade ih.1.first,upgrade ih.1.last⟩
    have he := ih.2.upgrade hx hy ih.1
    exact ⟨hi hf ih.1 (he.le (by decide)),he⟩

theorem unique (hx : System M X) (hy : System M Y) (hi : Raises X Y)
    (hs : Spatial (vanish p 0) 2 X Y) (hL : Agreement (vanish p 0) 4 X Y) :
    Y.a = X.a ∧ Y.b = X.b := by
  have h := along hx hy hi hs hL
  refine determined hx hy ⟨jet_flat.mpr fun i => (h i).1.first,
    jet_flat.mpr fun i => (h i).1.last⟩ ?_
  exact ⟨fun i j hij => mem_flat.mpr fun k => (h k).2.first i j hij,
    fun i j hij => mem_flat.mpr fun k => (h k).2.mixed i j hij,
    fun i j hij => mem_flat.mpr fun k => (h k).2.slope i j hij,
    fun i j hij => mem_flat.mpr fun k => (h k).2.cross i j hij⟩

end Heat.Helmholtz.Recovery
