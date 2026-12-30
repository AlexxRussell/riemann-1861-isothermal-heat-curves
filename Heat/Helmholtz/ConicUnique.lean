module

public import Heat.Helmholtz.ConicJacobian

@[expose] public section

/-! When the seven rows have no common projective rank drop, a single order-twelve spatial jet determines the global triple. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {p : Point} {B : Set Point} {n : ℕ} {G H : Fin 3 → germs p} {σ : Fin 3 → ℝ}
  {a b c d e f : Scalar} {μ ν ρ : ℝ}

def roots (G : Fin 3 → germs p) := principal (adj G)

structure Closed (G : Fin 3 → germs p) : Prop where
  infinity : (leading (roots G)).natDegree = 12
  finite : Full (roots G)

lemma Closed.table (h : Closed G) : Table (roots G) :=
  ⟨fun k _ => principal_degree _ k,h.infinity⟩

def Decisive (G : Fin 3 → germs p) :=
  ∀ {d : ℕ} {L : Dual}, 13 ≤ d → Tests d (roots G) L → Kills d L

lemma Closed.decisive (h : Closed G) : Decisive G :=
  fun hd ht => full_kills h.table h.finite hd ht

theorem advance (h : Decisive G) (hG : jac G = 0) (hH : jac H = 0)
    (he : ∀ i, Eigen (σ i) ((H-G) i)) (hn : 12 ≤ n)
    (hh : ∀ i, (H-G) i ∈ vanish p n) : ∀ i, (H-G) i ∈ vanish p (n+1) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have hz := sharp hG hH hh
  rw [show m+m+1 = (m+1)+(m+1)-1 by omega] at hz
  exact raise ⟨fun i => (he i).trace (hh i),hh⟩
    (h (by omega) (equations (by omega) he hh hz))

theorem germ_unique (h : Decisive G) (hG : jac G = 0) (hH : jac H = 0)
    (he : ∀ i, Eigen (σ i) ((H-G) i)) (hh : ∀ i, (H-G) i ∈ vanish p 12) : H = G := by
  have hv (n : ℕ) : ∀ i, (H-G) i ∈ vanish p (n+12) := by
    induction n with
    | zero => exact hh
    | succ k ih => exact advance h hG hH he (by omega) ih
  funext i
  apply sub_eq_zero.mp
  exact separated _ (fun n => restrict (hv n i) (by omega))

theorem Decisive.unique (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b c μ ν ρ) (hs : Triple B d e f μ ν ρ)
    (h : Decisive (input ho hx ht)) (hj : Agree 12 a b c d e f p) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B := by
  have he (i : Fin 3) : Eigen (![μ,ν,ρ] i) ((input ho hx hs - input ho hx ht) i) :=
    (input_wave ho hx hs i).sub (input_wave ho hx ht i)
  have hu := germ_unique h (input_rank ho hx ht) (input_rank ho hx hs) he
    ((agree_iff ho hx ht hs).mp hj)
  have hj' (n : ℕ) : Agree n a b c d e f p :=
    (agree_iff ho hx ht hs).mpr (by rw [hu,sub_self]; exact fun _ => (vanish p _).zero_mem)
  exact ⟨continue_jet (Reg.eigen_analytic ho ht.first) (Reg.eigen_analytic ho hs.first)
      hc hx (fun n => (hj' (n+3)).1),
    continue_jet (Reg.eigen_analytic ho ht.second) (Reg.eigen_analytic ho hs.second)
      hc hx (fun n => (hj' (n+3)).2.1),
    continue_jet (Reg.eigen_analytic ho ht.third) (Reg.eigen_analytic ho hs.third)
      hc hx (fun n => (hj' (n+3)).2.2)⟩

theorem unique (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b c μ ν ρ) (hs : Triple B d e f μ ν ρ)
    (h : Closed (input ho hx ht)) (hj : Agree 12 a b c d e f p) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B :=
  Decisive.unique ho hc hx ht hs h.decisive hj

end Heat.Helmholtz.Conic
