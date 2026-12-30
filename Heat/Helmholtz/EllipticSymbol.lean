module

public import Heat.Helmholtz.EllipticPoint

@[expose] public section

/-! A defective harmonic cubic is supported on a single isotropic line. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ten3 Vec3 part horiz trans size)
open Recovery (Cube Harmonic Kernel Model Law System)
open Roots (vec mat ten poly)

variable {R S : Cube} {K : Ten3 ℂ} {A B N L : Vec3 ℂ} {t z : ℂ}

def Pure (K : Ten3 ℂ) (L : Vec3 ℂ) :=
  ∀ i, ∃ c : ℂ, ∀ j k, K i j k = c * L j * L k

lemma pure (hk : Harmonic K) (hn : Singular.rad K N) (hb : size N B ≠ 0)
    (ht : t^2 = -(N ⬝ᵥ N))
    (he : part K B (trans N B) = t • part K B B) :
    Pure K (horiz N B+t • trans N B) := by
  intro i
  refine ⟨part K B B i/(size N B)^2,fun j k => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  rw [Singular.decompose hk hn,Singular.trace hk hn hb,he]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [← mul_assoc ((size N B)^2),← mul_assoc ((size N B)^2),
    mul_div_cancel₀ _ (pow_ne_zero 2 hb)]
  linear_combination -part K B B i * trans N B j * trans N B k * ht

lemma Pure.contract (h : Pure K L) (A : Vec3 ℂ) (i : Fin 3) :
    ∃ c : ℂ, (∀ j k, K i j k = c*L j*L k) ∧ part K A A i = c*(A ⬝ᵥ L)^2 := by
  obtain ⟨c,hc⟩ := h i
  refine ⟨c,hc,?_⟩
  simp only [part,Singular.bil_sum,hc,sq,dotProduct,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma Pure.vanish (h : Pure K L) (hl : L ⬝ᵥ L = 0) : part K L L = 0 := by
  funext i
  obtain ⟨c,_,hc⟩ := h.contract L i
  rw [hc,hl]
  simp

open scoped ComplexOrder in
lemma Pure.zero (h : Pure K L) (hl : L ≠ 0) (he : part K (star L) (star L) = 0) :
    K = 0 := by
  have hn : star L ⬝ᵥ L ≠ 0 := mt dotProduct_star_self_eq_zero.mp hl
  funext i j k
  obtain ⟨c,hc,ht⟩ := h.contract (star L) i
  rw [he,Pi.zero_apply] at ht
  have hz := (mul_eq_zero.mp ht.symm).resolve_right (pow_ne_zero 2 hn)
  simp only [hc,hz,zero_mul,Pi.zero_apply]

end Heat.Helmholtz.Elliptic
