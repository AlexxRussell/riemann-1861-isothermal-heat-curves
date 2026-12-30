module

public import Heat.Helmholtz.ConicTwo

@[expose] public section

/-! The two-dimensional bound governs actual thirteenth jets at fixed twelfth jet. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {B : Set Point} {n : ℕ} {G H : Fin 3 → germs p} {σ : Fin 3 → ℝ}
  {a b c d e f : Scalar} {μ ν ρ : ℝ} {z w : ℂ} {i j : Fin 3}

def residual (n : ℕ) (G : Fin 3 → germs p) := space p n (roots G) (family (roots G))

lemma realizes (hG : jac G = 0) (hH : jac H = 0)
    (he : ∀ i, Eigen (σ i) ((H-G) i)) (hn : 12 ≤ n)
    (hh : ∀ i, (H-G) i ∈ vanish p n) :
    project p (n+1) H - project p (n+1) G ∈ residual n G := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have hz := sharp hG hH hh
  rw [show m+m+1 = (m+1)+(m+1)-1 by omega] at hz
  have ht := equations (by omega) he hh hz
  rw [← map_sub]
  exact mem_space.mpr ⟨ht,ht.reads (by omega),_,⟨fun i => (he i).trace (hh i),hh⟩,rfl⟩

lemma actual (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ)
    (hs : Triple B d e f μ ν ρ) (hn : 12 ≤ n) (hj : Agree n a b c d e f p) :
    project p (n+1) (input ho hx hs) - project p (n+1) (input ho hx ht) ∈
      residual n (input ho hx ht) :=
  realizes (input_rank ho hx ht) (input_rank ho hx hs)
    (fun i => (input_wave ho hx hs i).sub (input_wave ho hx ht i)) hn
    ((agree_iff ho hx ht hs).mp hj)

lemma separates (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ)
    (hs : Triple B d e f μ ν ρ) (hj : Agree n a b c d e f p) :
    project p (n+1) (input ho hx hs) = project p (n+1) (input ho hx ht) ↔
      Agree (n+1) a b c d e f p := by
  have hh := (agree_iff ho hx ht hs).mp hj
  have he (i : Fin 3) : Eigen (![μ,ν,ρ] i) ((input ho hx hs - input ho hx ht) i) :=
    (input_wave ho hx hs i).sub (input_wave ho hx ht i)
  rw [← sub_eq_zero,← map_sub,agree_iff ho hx ht hs]
  exact pair_kernel ⟨fun i => (he i).trace (hh i),hh⟩

def Two (n : ℕ) (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ) :=
  let M := residual n (input ho hx ht)
  let D := project p (n+1)
  FiniteDimensional ℝ M ∧ Module.finrank ℝ M ≤ 2 ∧
    (∀ d e f, ∀ hs : Triple B d e f μ ν ρ, Agree n a b c d e f p →
      D (input ho hx hs) - D (input ho hx ht) ∈ M) ∧
    ∀ d e f d' e' f', ∀ hs : Triple B d e f μ ν ρ, ∀ hs' : Triple B d' e' f' μ ν ρ,
      Agree n a b c d e f p → Agree n a b c d' e' f' p →
      (D (input ho hx hs') = D (input ho hx hs) ↔ Agree (n+1) d e f d' e' f' p)

theorem two (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ) (hn : 12 ≤ n)
    (hlead : (leading (roots (input ho hx ht))).natDegree = 12)
    (hsites : Pair (family (roots (input ho hx ht))) z w i j) :
    Two n ho hx ht := by
  have table : Table (roots (input ho hx ht)) := ⟨fun k _ => principal_degree _ k,hlead⟩
  obtain ⟨hfd,hd⟩ := hsites.dimension (p := p) table hn table.short
  refine ⟨hfd,hd,fun _ _ _ hs => actual ho hx ht hs hn,?_⟩
  intro d e f d' e' f' hs hs' h h'
  apply separates ho hx hs hs'
  apply (agree_iff ho hx hs hs').mpr
  intro k
  have h₀ := (vanish p n).sub_mem ((agree_iff ho hx ht hs').mp h' k)
    ((agree_iff ho hx ht hs).mp h k)
  simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using h₀

end Heat.Helmholtz.Conic
