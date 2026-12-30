module

public import Heat.Helmholtz.InverseContact

@[expose] public section

/-! The null-direction generating polynomial of all spatial derivatives, with the direction fixed during differentiation. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {ι : Type*}

lemma read_solid (p : Point) : (read p).comp (solid p) = RingHom.id ℂ := by
  ext z
  rfl

lemma q_read (p : Point) (i : Fin 3) : (qcoord p i).map (read p) = coord i := by
  rw [qcoord,Polynomial.map_map,read_solid,Polynomial.map_id]

def column : ℕ → germs p → Bin p
  | 0, a => C (lift p a)
  | k+1, a => ∑ i, column k (diff (axis i) a) * qcoord p i

def stream (k : ℕ) (u : Fin 3 → germs p) := ∑ i, column k (u i) * qcoord p i

lemma flow_column (k : ℕ) (a : germs p) :
    flow p (column k a) = column (k+1) a := by
  induction k generalizing a with
  | zero => simp only [column,flow_C,cd_lift]
  | succ k ih =>
    rw [column,map_sum,column]
    apply Finset.sum_congr rfl
    intro i _
    rw [flow_mul,ih,flow_q,mul_zero,add_zero]

lemma flow_stream (k : ℕ) (u : Fin 3 → germs p) :
    flow p (stream k u) = stream (k+1) u := by
  simp only [stream,map_sum,flow_mul,flow_column,flow_q,mul_zero,add_zero]

lemma read_column (k : ℕ) (A : ι → germs p) (i : ι) :
    (column k (A i)).map (read p) = bump k A i := by
  induction k generalizing ι with
  | zero => rw [column,bump,Polynomial.map_C,ScalarJet.read_lift]
  | succ k ih =>
    rw [column,Polynomial.map_sum,bump,lowerRow]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.map_mul,q_read,←ih]
    rfl

lemma column_at (s : Option ℂ) (k : ℕ) (a : germs p) :
    spot s (2*k) ((column k a).map (read p)) = J (direction s) k a := by
  rw [read_column k (fun _ : Unit => a) (),spot_bump]

lemma column_bound (k : ℕ) (a : germs p) :
    ((column k a).map (read p)).natDegree ≤ 2*k := by
  rw [read_column k (fun _ : Unit => a) ()]
  exact bump_degree _ _ _

lemma stream_at (s : Option ℂ) (k : ℕ) (u : Fin 3 → germs p) :
    spot s (2*(k+1)) ((stream k u).map (read p)) = alongC (direction s) k u := by
  rw [stream,Polynomial.map_sum,map_sum,alongC,Nat.mul_succ]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,q_read,spot_mul s (column_bound _ _) (coord_degree _),column_at]
  rfl

def bend (m l : germs p) := column 1 m * column 2 l - column 2 m * column 1 l

lemma bend_degree (m l : germs p) : ((bend m l).map (read p)).natDegree ≤ 6 := by
  simp only [bend,Polynomial.map_sub,Polynomial.map_mul]
  exact (natDegree_sub_le _ _).trans (max_le (deg_mul (column_bound _ _) (column_bound _ _))
    (deg_mul (column_bound _ _) (column_bound _ _)))

def wr (w : Direction) (m l : germs p) :=
  J w 1 m * J w 2 l - J w 2 m * J w 1 l

lemma bend_at (s : Option ℂ) (m l : germs p) :
    spot s 6 ((bend m l).map (read p)) = wr (direction s) m l := by
  simp only [bend,Polynomial.map_sub,Polynomial.map_mul,map_sub]
  rw [spot_mul s (column_bound 1 m) (column_bound 2 l),
    spot_mul s (column_bound 2 m) (column_bound 1 l),column_at,column_at,column_at,column_at]
  rfl

end Heat.Helmholtz.Invertible
