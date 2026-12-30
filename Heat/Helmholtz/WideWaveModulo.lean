module

public import Heat.Helmholtz.WideWaveRows

@[expose] public section

/-! A noncharacteristic line reduces both symbol equations modulo one quadratic. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
variable {R : Rows} {f g : RingC →ₗ[ℂ] ℂ}

structure Solves (R : Rows) (f g : RingC →ₗ[ℂ] ℂ) : Prop where
  low : ∀ P : RingC, P.natDegree ≤ 4 → f (P*R.a) + g (P*R.b) = 0
  high : ∀ P : RingC, P.natDegree ≤ 2 → f (P*R.c) + g (P*R.d) = 0

def Kills (K : RingC) (f : RingC →ₗ[ℂ] ℂ) :=
  ∀ P : RingC, P.natDegree ≤ 10 → f (P*K) = 0

lemma Kills.mod_eq (h : Kills K f) (hk : K.natDegree = 2)
    (hp : P.natDegree ≤ 12) (hq : Q.natDegree ≤ 12) (hd : K ∣ P-Q) :
    f P = f Q := by
  obtain ⟨T,hT⟩ := hd
  have ht : T.natDegree ≤ 10 := by
    by_cases hz : T = 0
    · simp [hz]
    have hn : K ≠ 0 := by intro hk'; simp [hk'] at hk
    have h' := natDegree_sub_le P Q
    rw [hT,natDegree_mul hn hz,hk] at h'
    omega
  rw [←sub_eq_zero,←map_sub,hT,mul_comm,h T ht]

lemma divide (hk : K.natDegree = 2) (P : RingC) :
    ∃ T U : RingC, T.natDegree ≤ 1 ∧ T + K*U = P := by
  refine ⟨P % K,P / K,?_,EuclideanDomain.mod_add_div _ _⟩
  have hd := natDegree_mod_lt P (show K.natDegree ≠ 0 by omega)
  omega

lemma span_mod (hk : K.natDegree = 2) (hc : IsCoprime (det R) K) (P Q : RingC) :
    ∃ U V : RingC, U.natDegree ≤ 1 ∧ V.natDegree ≤ 1 ∧
      K ∣ P-(U*R.a+V*R.c) ∧ K ∣ Q-(U*R.b+V*R.d) := by
  obtain ⟨x,y,hxy⟩ := hc
  unfold det at hxy
  obtain ⟨U,T,hu,ht⟩ := divide hk (x*(P*R.d-Q*R.c))
  obtain ⟨V,S,hv,hs⟩ := divide hk (x*(Q*R.a-P*R.b))
  refine ⟨U,V,hu,hv,⟨P*y+T*R.a+S*R.c,?_⟩,⟨Q*y+T*R.b+S*R.d,?_⟩⟩
  · linear_combination -P*hxy - R.a*ht - R.c*hs
  linear_combination -Q*hxy - R.b*ht - R.d*hs

lemma Solves.combine (h : Solves R f g) (hu : P.natDegree ≤ 4) (hv : Q.natDegree ≤ 2) :
    f (P*R.a+Q*R.c) + g (P*R.b+Q*R.d) = 0 := by
  rw [map_add,map_add,add_add_add_comm,h.low _ hu,h.high _ hv,add_zero]

lemma Solves.kills (h : Solves R f g) (hf : Kills K f) (hg : Kills K g)
    (hk : K.natDegree = 2) (hc : IsCoprime (det R) K)
    (hp : P.natDegree ≤ 12) (hq : Q.natDegree ≤ 12) : f P + g Q = 0 := by
  obtain ⟨U,V,hu,hv,ha,hb⟩ := span_mod hk hc P Q
  have h₁ : U.natDegree ≤ 4 := by omega
  have h₂ : V.natDegree ≤ 2 := by omega
  rw [hf.mod_eq hk hp (natDegree_add_le_of_degree_le
    (deg_mul h₁ R.ha) (deg_mul h₂ R.hc)) ha,
    hg.mod_eq hk hq (natDegree_add_le_of_degree_le
    (deg_mul h₁ R.hb) (deg_mul h₂ R.hd)) hb]
  exact h.combine h₁ h₂

end WideWave

end Heat.Helmholtz.Rational
