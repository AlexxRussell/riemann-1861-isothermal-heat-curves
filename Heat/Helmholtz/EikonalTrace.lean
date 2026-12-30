module

public import Heat.Helmholtz.EikonalShape

@[expose] public section

/-! Divergence, coordinate frames and the trace of the squared shape operator. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

def base (p : Point) (i : Fin 3) : V p := Pi.single i 1

lemma base_dot (A : V p) (i : Fin 3) : base p i ⬝ᵥ A = A i := by simp [base]

lemma move_base (A : V p) (i : Fin 3) : move A (base p i) = 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simp [move,base,along_one]
  simp [move,base,h,along_zero]

lemma base_move (A : V p) (i j : Fin 3) :
    move (base p i) A j = G (A j) i := base_dot _ _

def divg (A : V p) := ∑ i, G (A i) i
def delta (f : Q p) := divg (G f)

lemma divg_eq (A : V p) : divg A = ∑ i, move (base p i) A i := by
  simp only [divg,base_move]

lemma divg_zero : divg (0 : V p) = 0 := by simp [divg,G_zero]

lemma divg_add (A B : V p) : divg (A+B) = divg A + divg B := by
  simp only [divg,Pi.add_apply,G_add,Finset.sum_add_distrib]

lemma divg_smul (A : V p) (f : Q p) : divg (f • A) = along A f + f * divg A := by
  simp only [divg,along,dotProduct,Pi.smul_apply,smul_eq_mul,G_mul,Pi.add_apply,
    Finset.sum_add_distrib,Finset.mul_sum]

lemma along_sum {ι : Type*} [Fintype ι] (A : V p) (f : ι → Q p) :
    along A (∑ i, f i) = ∑ i, along A (f i) := by
  simp only [along,dotProduct,G_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma trace_shape (hn : N ⬝ᵥ N = 1) (hl : L ⬝ᵥ L = 0) (k t : Q p) :
    (∑ i, (k • plane N (base p i) + (t*(base p i ⬝ᵥ L)) • L) i) = 2*k := by
  simp only [plane,base_dot,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    show ∀ i, base p i i = 1 from fun i => Pi.single_eq_same _ _,mul_sub,mul_one,
    mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  change (∑ _ : Fin 3, k) - k * (N ⬝ᵥ N) + t*(L ⬝ᵥ L) = _
  rw [hn,hl,Fin.sum_univ_three]
  ring

end Heat.Helmholtz.Elliptic
