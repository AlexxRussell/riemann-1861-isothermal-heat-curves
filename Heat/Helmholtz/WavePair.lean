module

public import Heat.Helmholtz.WaveSymbol

@[expose] public section

/-! A common null kernel vector for the seven rows gives a homogeneous triple satisfying all the original linear tests. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


lemma twice_functional (p : Point) (w : Direction) (n : ℕ) (P : RingC) (c : ℂ) :
    2 * form n (model p w n c) P =
      c * functional p w n P + star c * functional p (star w) n P :=
  twice _ _ _ _ _

lemma packet_reads (p : Point) (n : ℕ) (w V : Direction) (U : Row)
    (R S : Direction) (x y : ℂ)
    (h : ∀ i, functional p w n (U i) = R i * x)
    (k : ∀ i, functional p (star w) n (U i) = S i * y)
    (he : V ⬝ᵥ R = 0) (hf : star V ⬝ᵥ S = 0) :
    pairing n (packet p w n V) U = 0 := by
  suffices 2 * pairing n (packet p w n V) U = 0 from
    (mul_eq_zero.mp this).resolve_left (by norm_num)
  rw [pairing_apply,Finset.mul_sum]
  simp only [packet,twice_functional,h,k,←mul_assoc,Finset.sum_add_distrib,←Finset.sum_mul]
  change (V ⬝ᵥ R)*x + (star V ⬝ᵥ S)*y = 0
  rw [he,hf,zero_mul,zero_mul,add_zero]

lemma symbol_star (w : Direction) (G : Fin 3 → germs p) (k : ℕ) :
    symbolC (star w) G k = star (symbolC w G k) := by
  funext i
  exact reflected_along w _ _

def Base (G : Fin 3 → germs p) (w V : Direction) :=
  ∀ k ≤ 6, V ⬝ᵥ symbolC w G k = 0

lemma Base.tests {V : Direction} (h : Base G w V) (hw : Isotropic w) (n : ℕ) :
    Tests n (Conic.roots G) (pairing n (packet p w n V)) := by
  intro k hk P hp
  obtain ⟨d,rfl⟩ : ∃ d, n = d+(k+1) := ⟨n-(k+1),by omega⟩
  have hd : P.natDegree ≤ 2*d := by omega
  apply packet_reads _ _ _ _ _ (symbolC w G k) (symbolC (star w) G k)
    (functional p w d P) (functional p (star w) d P)
  · exact functional_row hw hd k G
  · exact functional_row (star_iso hw) hd k G
  · exact h _ hk
  rw [symbol_star,star_dotProduct_star,dotProduct_comm,h k hk,star_zero]

end Heat.Helmholtz.Wave
