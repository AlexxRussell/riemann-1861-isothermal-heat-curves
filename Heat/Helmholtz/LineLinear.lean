module

public import Heat.Helmholtz.LineRead

@[expose] public section

/-! The twelve readings form a real linear map and depend only on fourth derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p u v t : Point} {q : ℝ} {n : ℕ} {a b : germs p}
  {μ : Fin 3 → ℝ} {H V : Fin 3 → germs p} {A : Fin 3 × Fin 3 → germs p}

scoped instance realGerm (p : Point) : Algebra ℝ (germs p) := (const p).toAlgebra

lemma scalar (r : ℝ) (f : germs p) : r • f = const p r * f := rfl

lemma shift_add (t : Point) (G H : Fin 3 → germs p) :
    shift t (G+H) = shift t G + shift t H :=
  funext fun i => diff_add t (G i) (H i)

lemma shift_smul (t : Point) (r : ℝ) (G : Fin 3 → germs p) :
    shift t (r • G) = r • shift t G := by
  funext i
  simp [shift,scalar]

lemma sig_smul (u v : Point) (n : ℕ) (r : ℝ) (f : germs p) :
    sig u v n (r • f) = r • sig u v n f := by
  induction n generalizing f with
  | zero =>
    simp [sig,scalar,Complex.real_smul]
    ring
  | succ n ih =>
    have he : diff u (r • f) = r • diff u f := by simp [scalar]
    rw [sig,he,ih,sig]

lemma signal_add (u v : Point) (w : Fin 3 → ℂ) (n : ℕ) (G H : Fin 3 → germs p) :
    signal u v w n (G+H) = signal u v w n G + signal u v w n H := by
  simp only [signal,Pi.add_apply,sig_add,mul_add,Finset.sum_add_distrib]

lemma signal_smul (u v : Point) (w : Fin 3 → ℂ) (n : ℕ) (r : ℝ) (G : Fin 3 → germs p) :
    signal u v w n (r • G) = r • signal u v w n G := by
  simp only [signal,Pi.smul_apply,sig_smul,mul_smul_comm,Finset.smul_sum]

def linearRead (u v t : Point) (A : Fin 3 × Fin 3 → germs p) :
    (Fin 3 → germs p) →ₗ[ℝ] Coords where
  toFun := read u v t A
  map_add' G H := by
    simp only [read,fourth,shift_add,signal_add,Complex.add_im,Prod.mk_add_mk,Prod.mk.injEq,
      and_true]
    funext i
    simp
  map_smul' r G := by
    simp only [read,fourth,shift_smul,signal_smul,Complex.smul_im,Prod.smul_mk,
      RingHom.id_apply,Prod.mk.injEq,and_true]
    funext i
    simp [scalar]

lemma signal_zero (u v : Point) (w : Fin 3 → ℂ) (hh : ∀ i, H i ∈ vanish p (n+1)) :
    signal u v w n H = 0 := by
  simp only [signal,sig_zero u v (hh _),mul_zero,Finset.sum_const_zero]

lemma read_four (u v t : Point) (A : Fin 3 × Fin 3 → germs p)
    (hh : ∀ i, H i ∈ vanish p 4) : linearRead u v t A H = 0 := by
  have hs {n : ℕ} {G : Fin 3 → germs p} (h : ∀ i, G i ∈ vanish p (n+1)) :
      ∀ i, shift t G i ∈ vanish p n := fun i => lower (h i) _
  have he : evaluate p ∘ fourth t H = 0 := funext fun i => eval_zero (hs (hs (hs (hs hh))) i)
  change read u v t A H = 0
  simp only [read,he,signal_zero u v _ (hs (hs (hs hh))),signal_zero u v _ (hs (hs hh)),
    signal_zero u v _ (hs hh),Complex.zero_im]
  rfl

end Heat.Helmholtz.Line
