module

public import Heat.Helmholtz.InverseTriple

@[expose] public section

/-! The exceptional points of the enlarged tests, if any, lie in a single conjugate pair and satisfy the Hermitian balance condition. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

variable {p : Point} {G : Fin 3 → germs p} {s : Sheet G}
  {a z b : ℂ} {q u v w : Direction}


def Exceptional (a : ℂ) (G : Fin 3 → germs p) (z : ℂ) :=
  ¬ Regular (atlas a G) z

lemma Exceptional.fails (h : Exceptional a G z) : Fails G (pole a z) := by
  apply failure_of_not_regular
  rintro ⟨M,⟨U,hu,V,hv,W,hw,rfl⟩,hm⟩
  exact h ⟨_,⟨_,Or.inl hu,_,Or.inl hv,_,Or.inl hw,rfl⟩,hm⟩

lemma Exceptional.first (h : Exceptional a G z) (hs : Valid s) :
    axisC G ⬝ᵥ pole a z ≠ 0 := hs.nonhorizontal (pole_null _ _) h.fails

lemma Exceptional.kills (h : Exceptional a G z) (hs : Valid s)
    (hq : Isotropic q) (hf : Fails G q) (he : q ⬝ᵥ pole a z ≠ 0) :
    response s (pole a z) ⬝ᵥ q = 0 := by
  by_contra hn
  apply h
  refine ⟨_,third_mem a hq hf,?_⟩
  rw [third_eval s]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (h.first hs)))
    (pow_ne_zero _ he)) hn

lemma Exceptional.balanced (h : Exceptional a G z) (hs : Valid s) :
    Balanced s (pole a z) :=
  h.kills hs (star_iso (pole_null _ _)) h.fails.conjugate (star_pair (pole_null _ _))

lemma Exceptional.opposite (h : Exceptional a G z) (hs : Valid s)
    (hq : Isotropic q) (hf : Fails G q) (he : q ⬝ᵥ pole a z ≠ 0) :
    star q ⬝ᵥ pole a z = 0 := by
  by_contra hn
  have hw := pole_null a z
  have hu : q ⬝ᵥ star (pole a z) ≠ 0 := by simpa using star_pair_ne hn
  exact response_ne s hw (three_orthogonal (star_iso hq) hq (star_iso hw)
    (star_pair hq) (star_pair_ne he) hu
    (h.kills hs (star_iso hq) hf.conjugate hn) (h.kills hs hq hf he) (h.balanced hs))

lemma Exceptional.two {x y : ℂ} (h : Exceptional a G z) (hs : Valid s)
    (hx : Exceptional a G x) (hy : Exceptional a G y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x = y := by
  have he (u : ℂ) (hu : Exceptional a G u) (hn : u ≠ z) :=
    h.opposite hs (pole_null a u) hu.fails (mt pole_incident hn)
  obtain ⟨c,_,hc⟩ := null_parallel (star_iso (pole_null _ _)) (pole_null _ _) (he x hx hxz)
  obtain ⟨d,_,hd⟩ := null_parallel (star_iso (pole_null _ _)) (pole_null _ _) (he y hy hyz)
  by_contra hn
  apply star_pair_ne (mt pole_incident hn : pole a x ⬝ᵥ pole a y ≠ 0)
  rw [hc,hd,smul_dotProduct,dotProduct_smul,(pole_null _ _).2,smul_zero,smul_zero]

def OffBalance (s : Sheet G) :=
  ∀ w, Isotropic w → Fails G w → ¬ Balanced s w

lemma off_of_positive (h : 0 < s.det) : OffBalance s := fun _ hw _ => unbalanced h hw

lemma Valid.full (hs : Valid s) (h : OffBalance s) (a z : ℂ) : Regular (atlas a G) z := by
  by_contra hn
  exact h _ (pole_null _ _) (Exceptional.fails hn) (Exceptional.balanced hn hs)

end Heat.Helmholtz.Invertible
