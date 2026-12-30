module

public import Heat.Helmholtz.UmbilicGerm

@[expose] public section

/-! Flat Codazzi identity in a varying, non-coordinate frame. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at lap Eigen)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {p : Point}

lemma walk_hess (f : germs p) (X Y : Vec p) :
    walk X (walk Y f) = walk (transport X Y) f + H f X Y := by
  change walk X (Y ⬝ᵥ Line.grad f) = _
  rw [walk_dot,dotProduct_comm Y]
  rfl

lemma walk_comm (f : germs p) (X Y : Vec p) :
    walk X (walk Y f) - walk Y (walk X f) = walk (transport X Y - transport Y X) f := by
  rw [walk_hess,walk_hess,H_symm f Y X]
  simp only [walk,sub_dotProduct]
  ring

lemma transport_comm (X Y Z : Vec p) :
    transport X (transport Y Z) - transport Y (transport X Z) =
      transport (transport X Y - transport Y X) Z :=
  funext fun i => walk_comm (Z i) X Y

lemma transport_left (X Y Z : Vec p) :
    transport (X - Y) Z = transport X Z - transport Y Z := by
  funext i
  simp only [transport,walk,sub_dotProduct,Pi.sub_apply]

lemma codazzi (m : germs p) (X Y Z : Vec p) :
    walk X (H m Y Z) - walk Y (H m X Z) =
      H m (transport X Y) Z + H m Y (transport X Z) -
      H m (transport Y X) Z - H m X (transport Y Z) := by
  unfold H
  rw [walk_dot,walk_dot]
  have he := congrArg (fun W => W ⬝ᵥ Z) (transport_comm X Y (Line.grad m))
  simp only [transport_left,sub_dotProduct] at he
  linear_combination he

lemma preserve_tangent {m : germs p} {X Y : Vec p}
    (hy : Y ⬝ᵥ Line.grad m = 0) (h : H m X Y = 0) :
    transport X Y ⬝ᵥ Line.grad m = 0 := by
  have hs := walk_dot X Y (Line.grad m)
  rw [hy,walk_zero,dotProduct_comm Y (transport _ _),show transport X (Line.grad m) ⬝ᵥ Y = 0 from h,
    add_zero] at hs
  exact hs.symm

end Heat.Helmholtz.Umbilic
