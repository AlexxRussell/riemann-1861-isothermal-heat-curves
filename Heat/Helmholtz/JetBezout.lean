module

public import Heat.Helmholtz.JetBlock

@[expose] public section

/-! A degree-bounded Bézout step on the binary null cone. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {d a b : ℕ} {A B : RingC} {L : RingC →ₗ[ℂ] ℂ}

def Kills (L : RingC →ₗ[ℂ] ℂ) (d a : ℕ) (A : RingC) : Prop :=
  ∀ P : RingC, P.natDegree + a ≤ d → L (P*A) = 0

def Apart (a b : ℕ) (A B : RingC) : Prop :=
  ∀ z, spot z a A ≠ 0 ∨ spot z b B ≠ 0

lemma bezout (ha : 0 < a) (ht : A.natDegree = a) (hb : B.natDegree ≤ b)
    (hd : a+b ≤ d) (he : IsCoprime A B) (hA : Kills L d a A) (hB : Kills L d b B)
    (P : RingC) (hp : P.natDegree ≤ d) : L P = 0 := by
  obtain ⟨u,v,hu⟩ := he
  have hm := natDegree_mod_lt (v*P) (show A.natDegree ≠ 0 by omega)
  let W := u*P + ((v*P)/A)*B
  let T := (v*P)%A
  have ht' : T.natDegree + b ≤ d := by dsimp [T]; omega
  have hh : W*A = P - T*B := by
    dsimp only [W,T]
    linear_combination P * hu + B * EuclideanDomain.div_add_mod (v*P) A
  have hw : W.natDegree + a ≤ d := by
    by_cases hz : W = 0
    · rw [hz,natDegree_zero]; omega
    have hn : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ht; omega
    rw [←ht,←natDegree_mul hz hn,hh]
    exact (natDegree_sub_le _ _).trans (max_le hp ((deg_mul le_rfl hb).trans ht'))
  have e := hA W hw
  rw [hh,map_sub,hB T ht',sub_zero] at e
  exact e

lemma apart_kills (ha : 0 < a) (hb : 0 < b) (hA : A.natDegree ≤ a) (hB : B.natDegree ≤ b)
    (hd : a+b ≤ d) (he : Apart a b A B) (h : Kills L d a A) (k : Kills L d b B)
    (P : RingC) (hp : P.natDegree ≤ d) : L P = 0 := by
  have hc : IsCoprime A B :=
    (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ A B).mpr fun z => he (some z)
  rcases he none with h₁ | h₂
  · have ht : A.natDegree = a := le_antisymm hA (le_natDegree_of_ne_zero h₁)
    exact bezout ha ht hB hd hc h k P hp
  have ht : B.natDegree = b := le_antisymm hB (le_natDegree_of_ne_zero h₂)
  exact bezout hb ht hA (by omega) hc.symm k h P hp

end Heat.Helmholtz.ScalarJet
