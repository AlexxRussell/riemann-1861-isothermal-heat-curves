module

public import Heat.Helmholtz.JetError

@[expose] public section

/-! A trace costs only one spatial derivative even after taking profile errors into account. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}


lemma trace_sub (u v : germs p) : Line.lap (u-v) = Line.lap u - Line.lap v := by
  simp only [Line.lap,diff_sub]
  ring

lemma trace_mul (u v : germs p) : Line.lap (u*v) =
    Line.lap u * v + u * Line.lap v + ∑ i, 2 * Line.grad u i * Line.grad v i := by
  simp only [Line.lap,diff_mul,diff_add,Fin.sum_univ_three,Line.grad]
  ring

def System.W (S : System p) := ∑ i, Line.grad S.r i ^ 2

lemma trace_profile (S : System p) (j : ℕ) :
    Err S 1 (j+1) (Line.lap (S.X j) - S.W * S.X (j+2)) := by
  have hf (t : Point) : Err S 1 (j+1) (diff t S.f) :=
    (Err.f (S := S) (n := 0) (m := j)).step t
  have hx : Err S 1 (j+1) (S.X (j+1)) := .profile le_rfl
  have he (i : Fin 3) :
      Err S 1 (j+1) (diff (axis i) (diff (axis i) (S.X j)) -
        Line.grad S.r i ^ 2 * S.X (j+2) - S.H j * diff (axis i) (diff (axis i) S.f)) := by
    rw [S.chain,diff_add,diff_mul,diff_mul,S.chain]
    apply ((hx.mul (diff (axis i) (diff (axis i) S.r))).add
      ((hf (axis i)).mul (diff (axis i) S.r * S.H (j+1) + diff (axis i) (S.H j)))).same
    unfold Line.grad
    ring
  have hd : Err S 1 (j+1) (Line.lap S.f) := by
    rw [S.drift]
    exact .add (.mul _ .f) (.mul _ (.g le_rfl))
  apply ((Err.sum he).add (hd.mul (S.H j))).same
  simp only [System.W,Fin.sum_univ_three,Line.lap]
  ring

lemma Err.trace (h : Err S n m u) : Err S (n+1) (m+2) (Line.lap u) := by
  induction h with
  | zero => simp only [Line.lap,diff_zero,zero_add]; exact .zero
  | f =>
    rw [S.drift]
    exact .add (.mul _ .f) (.mul _ (.g (by omega)))
  | g he =>
    rw [S.wave]
    exact .mul _ (.g (by omega))
  | @profile n m j he =>
    have hh := (trace_profile S j).up (i := n+1) (j := m+2) (by omega) (by omega)
    exact (hh.add (Err.mul S.W (Err.profile (j := j+2) (by omega)))).same (sub_add_cancel _ _)
  | add _ _ ih ij => rw [Line.lap_add]; exact ih.add ij
  | @mul n m x c h ih =>
    rw [trace_mul]
    exact .add (.add (.mul _ (h.up (by omega) (by omega))) (.mul _ ih))
      (.sum (fun i => .mul _ ((h.step (axis i)).up le_rfl (by omega))))
  | step t _ ih => rw [lap_diff]; exact ih.step t
  | up _ he hh ih => exact ih.up (by omega) (by omega)

end Heat.Helmholtz.ScalarJet
