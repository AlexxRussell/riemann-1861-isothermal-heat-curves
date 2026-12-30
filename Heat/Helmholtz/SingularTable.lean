module

public import Heat.Helmholtz.SingularPanel

@[expose] public section

/-! Any basic mode has an analytic two-label profile. Its Laplacian has only one coefficient varying vertically. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ m l h z : germs p} {q : Point} {κ : ℝ}

open Recovery (Rows Tracks)
open Null (atPoint)

lemma rows_of_basic (h : IsUnit ((Line.grad m ⨯₃ Line.grad b) ⬝ᵥ
    (Line.grad m ⨯₃ Line.grad b))) (he : walk (Line.grad m ⨯₃ Line.grad b) f = 0) :
    ∃ F : Rows p, Tracks m b F ∧ F 0 0 = f := by
  obtain ⟨R,hR,rfl⟩ := Null.rep m
  obtain ⟨B,hB,rfl⟩ := Null.rep b
  obtain ⟨A,hA,rfl⟩ := Null.rep f
  have hu := (h.map (evaluate p)).ne_zero
  rw [Line.grad_at,Line.grad_at,Line.cross_pack,Line.dot_pack,Line.evaluate_at] at hu
  have hs : Fiber.Submersion R B p := by
    refine ⟨hR,hB,fun hz => hu ?_⟩
    change (gradient R p ⨯₃ gradient B p) ⬝ᵥ (gradient R p ⨯₃ gradient B p) = 0
    rw [hz,zero_dotProduct]
  rw [Line.grad_at,Line.grad_at,Line.cross_pack,Umbilic.walk_pack,Null.zero_iff] at he
  obtain ⟨G,hG,hg⟩ := hs.factor ⟨hA,he⟩
  refine ⟨_,Recovery.table_tracks hs hG,?_⟩
  rw [Recovery.table_at,Null.eq_iff]
  exact hg.symm

lemma Panel.rows (k : Panel M X m κ) (hf : walk X.field f = 0) :
    ∃ F : Rows p, Tracks m X.b F ∧ F 0 0 = f := by
  obtain ⟨g,hg,he⟩ := k.split
  rw [walk,he,smul_dotProduct,smul_eq_mul] at hf
  exact rows_of_basic k.across ((mul_eq_zero.mp hf).resolve_left hg.ne_zero)

variable {F : Rows p}

lemma track_grad (hF : Tracks m b F) (i j : ℕ) :
    Line.grad (F i j) = F (i+1) j • Line.grad m + F i (j+1) • Line.grad b :=
  funext (hF i j)

lemma track_lap (hF : Tracks m b F) :
    Line.lap (F 0 0) = F 1 0 * Line.lap m + F 0 1 * Line.lap b +
      F 2 0 * speed m + 2 * F 1 1 * walk (Line.grad m) b + F 0 2 * speed b := by
  rw [← Recovery.div_gradient,track_grad hF,Recovery.div_add,Recovery.div_smul,
    Recovery.div_smul,Recovery.div_gradient,Recovery.div_gradient,
    track_grad hF,track_grad hF]
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (Line.grad b) (Line.grad m),Nat.reduceAdd,speed,walk]
  ring

lemma track_affine (hF : Tracks m b F) (he : F 0 2 = 0) : AffineOver m b (F 0 0) := by
  have hv : Line.grad (F 0 1) = F 1 1 • Line.grad m := by
    rw [track_grad hF,he,zero_smul,add_zero]
  refine ⟨F 0 0 - F 0 1*b,F 0 1,⟨F 1 0-b*F 1 1,?_⟩,⟨_,hv⟩,by ring⟩
  rw [grad_sub,grad_mul,hv,track_grad hF,sub_smul,mul_smul]
  abel

end Heat.Helmholtz.Singular
