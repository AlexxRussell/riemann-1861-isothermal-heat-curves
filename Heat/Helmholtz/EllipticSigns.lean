module

public import Heat.Helmholtz.EllipticRadical

@[expose] public section

/-! Both conjugate characteristic sheets over strictly positive discriminant. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

open Singular (det)
variable {p : Point} {H K : Model p} {ζ : ℂ} {r s : germs p} {M : Recovery.Law}

def signed (H : Model p) (r : germs p) : Q p := ⟨-H.V 0 0,r⟩

lemma signed_branch (hr : r^2 = det H) (hn : evaluate p r ≠ 0) : Branch H (signed H r) := by
  constructor
  · have hh : signed H r = -(row H.V 0 0) + imag p * emb p r := by
      rw [row,← map_neg]
      exact (express (signed H r)).symm
    rw [hh]
    have hk := congrArg (emb p) hr
    rw [Singular.det,map_sub,map_pow,map_pow] at hk
    unfold row
    linear_combination (emb p r)^2 * imag_sq p - hk
  apply unit
  rw [gap,map_mul,map_ofNat,map_add,ev_v]
  apply mul_ne_zero two_ne_zero
  intro hz
  apply hn
  have he := congrArg Complex.im hz
  simpa only [Complex.add_im,Complex.ofReal_im,Complex.zero_im,add_zero,ev_im,signed] using he

def upper (hp : 0 < evaluate p (det H)) := signed H (radical hp)
def lower (hp : 0 < evaluate p (det H)) := signed H (-radical hp)

lemma upper_branch (hp : 0 < evaluate p (det H)) : Branch H (upper hp) :=
  signed_branch (radical_sq hp) (radical_pos hp).ne'

lemma lower_branch (hp : 0 < evaluate p (det H)) : Branch H (lower hp) :=
  signed_branch (by rw [neg_sq,radical_sq]) (by rw [map_neg]; exact neg_ne_zero.mpr (radical_pos hp).ne')

lemma signs (hz : Roots.Root H ζ) (hn : ζ.im ≠ 0) :
    ∃ hp : 0 < evaluate p (det H), ev p (upper hp) = ζ ∨ ev p (lower hp) = ζ := by
  obtain ⟨hr,hi⟩ := hz.elliptic hn
  have he : evaluate p (det H) = ζ.im^2 := by
    rw [Singular.det,map_sub,map_pow]
    unfold Roots.coeff Singular.pivot at hi
    linear_combination hi
  have hp : 0 < evaluate p (det H) := he.symm ▸ sq_pos_of_ne_zero hn
  have hs : (evaluate p (radical hp))^2 = ζ.im^2 := by rw [← map_pow,radical_sq,he]
  refine ⟨hp,?_⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hh|hh
  · left
    apply Complex.ext
    · rw [ev_re,upper,signed]
      change evaluate p (-H.V 0 0) = _
      rw [map_neg,hr]
      rfl
    exact hh
  right
  apply Complex.ext
  · change evaluate p (-H.V 0 0) = _
    rw [map_neg,hr]
    rfl
  change evaluate p (-radical hp) = _
  rw [map_neg,hh,neg_neg]

end Heat.Helmholtz.Elliptic
