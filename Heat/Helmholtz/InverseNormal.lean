module

public import Heat.Helmholtz.InverseTurn

@[expose] public section

/-! The normal component of every leading deformation vanishes already for the original seven rows. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


open Submodule.IsPrincipal

variable {p : Point} {G : Fin 3 → germs p} {s : Sheet G}
  {R : ℕ → Row} {W : Row} {L : Dual} {P : RingC} {d : ℕ} {a z : ℂ}

def normal (s : Sheet G) : Row := ![C (-ev s.m),C (-ev s.l),C (1 : ℂ)]

lemma normal_bound (s : Sheet G) : Bounded 0 (normal s) := by
  intro i
  fin_cases i <;> simp [normal]

def polarForm (a : ℂ) (G : Fin 3 → germs p) :=
  reciprocal a (Conic.roots G) 0 2

lemma eval_row (a z : ℂ) (k : ℕ) (G : Fin 3 → germs p) (i : Fin 3) :
    (reciprocal a (Conic.roots G) k i).eval z = symbolC (pole a z) G k i :=
  congrFun (reciprocal_eval a z k G) i

lemma polar_eval (a z : ℂ) (s : Sheet G) :
    (polarForm a G).eval z = axisC G ⬝ᵥ pole a z := by
  rw [polarForm,eval_row,s.graph.symbol]
  rfl

lemma row_zero (a : ℂ) (s : Sheet G) :
    reciprocal a (Conic.roots G) 0 = polarForm a G • normal s := by
  funext i
  apply Polynomial.funext
  intro z
  rw [Pi.smul_apply,smul_eq_mul,eval_mul,polar_eval a z s,eval_row,s.graph.symbol]
  fin_cases i <;> simp [graphRow,leib,jets,normal,vectorJets,J,alongC_zero,axisC] <;> ring

lemma reduced_constant (h : Table R) (hd : 13 ≤ d) (ht : Tests d R L)
    (hw : Bounded 0 W) (hz : R 0 = P • W)
    (he : ∀ z, P.eval z = 0 → Regular (family R) z)
    (Q : RingC) (hq : Q.natDegree ≤ 2*d) : L (Q • W) = 0 := by
  let I := reductionIdeal d R L W
  have hp : P ∈ I := by
    intro Q
    rw [mul_smul,←hz]
    exact reduce_row h hd ht (by decide) Q
  have hi : minors (family R) ⊆ I :=
    fun _ hm => family_minor h hd h.short (ht.reads hd) hm W
  have hu : IsUnit (generator I) := by
    by_contra hn
    obtain ⟨z,hr⟩ := IsAlgClosed.exists_root (generator I) (mt isUnit_iff_degree_eq_zero.mpr hn)
    obtain ⟨T,hT⟩ := (mem_iff_generator_dvd I).mp hp
    exact regular_generator I hi (he z (by rw [hT,eval_mul,hr.eq_zero,zero_mul])) hr.eq_zero
  have h₁ : (1:RingC) ∈ I := (mem_iff_generator_dvd I).mpr hu.dvd
  have h₂ : Reduced d R L ((Q*1) • W) := h₁ Q
  rw [mul_one] at h₂
  exact h₂.vanish h (by omega) ht (by simpa using hw.smul hq)

lemma failure_of_not_regular (he : ¬ Regular (family (reciprocal a (Conic.roots G))) z) :
    Fails G (pole a z) := by
  intro i hi j hj k hk
  by_contra hx
  exact he ⟨_,⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,rfl⟩,
    by rw [reciprocal_det]; exact hx⟩

theorem Valid.normal_zero (h : Valid s) (hd : 13 ≤ d) (ht : Tests d (Conic.roots G) L)
    (P : RingC) (hp : P.natDegree ≤ 2*d) : L (P • normal s) = 0 := by
  obtain ⟨a,ha⟩ := (eventually_eval_ne_zero_cofinite h.leading_ne).exists
  have hb : Degrees (Conic.roots G) := fun k _ => principal_degree _ k
  have he (z : ℂ) (hz : (polarForm a G).eval z = 0) :
      Regular (family (reciprocal a (Conic.roots G))) z := by
    rw [polar_eval a z s] at hz
    by_contra hn
    exact h.nonhorizontal (pole_null _ _) (failure_of_not_regular hn) hz
  have hh := reduced_constant (reciprocal_table hb ha) hd (Conic.transport a hb ht)
    (normal_bound s) (row_zero a s) he _ (turn_deg a hp)
  have hh' : restore a (2*d) (turn a (2*d) P • normal s) = P • normal s := by
    funext i
    change undo a (2*d) (turn a (2*d) P * normal s i) = P * normal s i
    fin_cases i <;> simp [normal,mul_comm _ (C _),←smul_eq_C_mul,undo_turn]
  rwa [transported,LinearMap.comp_apply,hh'] at hh

end Heat.Helmholtz.Invertible
