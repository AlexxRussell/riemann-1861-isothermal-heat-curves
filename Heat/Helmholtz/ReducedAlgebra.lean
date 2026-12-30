module

public import Heat.Helmholtz.RealizeLocal

@[expose] public section

/-! Change generators in a rational differential system and keep all original coordinates in the localized algebra. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}

lemma polynomial {t : J → Batch p} (h : ∀ j, Known (readAt p) s (t j)) (q : Poly J) :
    Known (readAt p) s (applyAt t q) := by
  induction q using MvPolynomial.induction_on with
  | C n =>
    rw [applyAt_C,←applyAt_C s n]
    exact Known.poly _
  | add f g hf hg => rw [map_add];exact hf.add hg
  | mul_X f j hf => rw [map_mul,applyAt_X];exact hf.mul (h j)

lemma substitute {t : J → Batch p} (h : ∀ j, Known (readAt p) s (t j))
    {f : Batch p} (hf : Known (readAt p) t f) : Known (readAt p) s f := by
  obtain ⟨D,N,hd,hn⟩ := hf
  apply (polynomial h D).cancel hd
  rw [hn]
  exact polynomial h N

lemma adjoin {L : SystemN K} {u : K → Batch p} (h : Graph L u)
    (a : Poly K) (ha : Good (readAt p) (applyAt u a)) :
    ∃ M : SystemN K, Graph M u ∧ ∀ i j,
      applyAt u a * (applyAt u (L.den i j) * extend M u (.inr (i,j))) = 1 := by
  let M : SystemN K := ⟨fun i j => a * L.den i j,fun i j => a * L.num i j⟩
  have hm : Graph M u := by
    intro i j
    simp only [M,map_mul,mul_assoc]
    exact ⟨ha.mul (h i j).1,congrArg (applyAt u a * ·) (h i j).2⟩
  exact ⟨M,hm,fun i j => by rw [←mul_assoc,←map_mul];exact hm.inverse i j⟩

lemma product {u : K → Batch p} [Fintype J] (D : J → Poly K)
    (h : ∀ j, Good (readAt p) (applyAt u (D j))) :
    Good (readAt p) (applyAt u (∏ j, D j)) := by
  intro x
  rw [map_prod,map_prod]
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => h j x)

theorem compress [Fintype J] [Nonempty K] {u : J → Batch p} (π : K → J)
    (h : ∀ i j, Known (readAt p) u (d i (u j)))
    (hr : ∀ j, Known (readAt p) (u ∘ π) (u j)) :
    ∃ M : SystemN K, Graph M (u ∘ π) ∧ ∀ j, u j ∈ algebra (extend M (u ∘ π)) := by
  have hs (i) (j) : Known (readAt p) (u ∘ π) (d i (u (π j))) := substitute hr (h i _)
  unfold Known at hs hr
  choose A B ha hb using hs
  choose D N hd hn using hr
  let L : SystemN K := ⟨A,B⟩
  have hl : Graph L (u ∘ π) := fun i j => ⟨ha i j,hb i j⟩
  obtain ⟨M,hm,hh⟩ := adjoin hl _ (product D hd)
  refine ⟨M,hm,fun j => ?_⟩
  let T := algebra (extend M (u ∘ π))
  have ht (q : Poly K) : applyAt (u ∘ π) q ∈ T := polynomial_mem T
    (fun k => coord (extend M (u ∘ π)) (.inl k)) q
  obtain ⟨k⟩ := ‹Nonempty K›
  have hw := hh 0 k
  let w := applyAt (u ∘ π) (L.den 0 k) * extend M (u ∘ π) (.inr (0,k))
  have hw' : w ∈ T := T.mul_mem (ht _) (coord _ _)
  obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ j)
  rw [hq,map_mul] at hw
  have he : u j = applyAt (u ∘ π) (N j) * applyAt (u ∘ π) q * w := by
    unfold w
    rw [←hn j]
    linear_combination -u j * hw
  rw [he]
  exact T.mul_mem (T.mul_mem (ht _) (ht _)) hw'

end Reduced

end Heat.Helmholtz.Rational
