module

public import Heat.Helmholtz.InverseDiff

@[expose] public section

/-! A first-order transverse derivative promotes a sequence of spatial zeros to parameter multiplicity. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {n : ℕ} {z : GA p} {A : Bin p}

def Transverse (z : GA p) :=
  read p ((flow p (Polynomial.X - C z)).eval z) ≠ 0

lemma promote_order (h : Transverse z)
    (ha : (Polynomial.X - C z)^(n+1) ∣ A)
    (hb : (Polynomial.X - C z)^(n+1) ∣ flow p A) :
    (Polynomial.X - C z)^(n+2) ∣ A := by
  let q : Bin p := Polynomial.X - C z
  obtain ⟨P,hP⟩ := ha
  obtain ⟨Q,hQ⟩ := hb
  change A = q^(n+1) * P at hP
  change flow p A = q^(n+1) * Q at hQ
  rw [hP,flow_mul,Derivation.leibniz_pow,Nat.succ_sub_one,smul_eq_mul,nsmul_eq_mul] at hQ
  have he : q^n * (((n+1:ℕ) : Bin p) * flow p q * P) =
      q^n * (q * (Q-flow p P)) := by
    rw [pow_succ] at hQ
    linear_combination hQ
  have he' : ((n+1:ℕ) : Bin p) * flow p q * P = q * (Q - flow p P) :=
    ((monic_X_sub_C z).pow n).isRegular.1 he
  have hz : q.eval z = 0 := by simp [q]
  have ht := congrArg (eval z) he'
  rw [eval_mul,eval_mul,eval_natCast,eval_mul,hz,zero_mul] at ht
  have hn : read p (((n+1:ℕ) : GA p) * (flow p q).eval z) ≠ 0 := by
    rw [map_mul,map_natCast]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) h
  obtain ⟨g,hg⟩ := ScalarJet.inverse hn
  have hh : P.eval z = 0 := by rw [←one_mul (P.eval z),←hg,mul_assoc,ht,mul_zero]
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr hh
  exact ⟨R,by rw [hP,hR]; unfold q; ring⟩

lemma order_of_chain (h : Transverse z)
    (hh : ∀ k ≤ n, ((flow p)^[k] A).eval z = 0) :
    (Polynomial.X - C z)^(n+1) ∣ A := by
  induction n generalizing A with
  | zero => rw [pow_one]; exact dvd_iff_isRoot.mpr (hh 0 le_rfl)
  | succ n ih =>
    apply promote_order h (ih (fun k hk => hh k (by omega)))
    exact ih (fun k hk => by rw [←Function.iterate_succ_apply]; exact hh _ (by omega))

lemma order_read (h : Transverse z)
    (hh : ∀ k ≤ n, ((flow p)^[k] A).eval z = 0) :
    (Polynomial.X - C (read p z))^(n+1) ∣ A.map (read p) := by
  obtain ⟨R,hR⟩ := order_of_chain h hh
  exact ⟨R.map (read p),by simp [hR]⟩

lemma transverse_of (ha : A.eval z = 0) (hb : read p ((flow p A).eval z) ≠ 0) :
    Transverse z := by
  obtain ⟨P,hP⟩ := dvd_iff_isRoot.mpr ha
  rw [hP,flow_mul,eval_add,eval_mul,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,
    add_zero,map_mul] at hb
  exact left_ne_zero_of_mul hb

end Heat.Helmholtz.Invertible
