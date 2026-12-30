module

public import Heat.Flows.FieldCodimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

variable {P : ℝ[X]}

theorem D_const (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) (c : ℝ) :
    D ho hi E (asField ho hi (constant B E I c)) = 0 := by
  rw [D_apply]
  apply Subtype.ext
  funext t x
  change laplacian (fun _ => c) x = 0
  simp [laplacian,coordinate]

theorem polynomial_zero (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I)
    (hP : ∀ x ∈ B, Fixed.annihilates B E I x P) :
    aeval (D ho hi E) (X * P) = 0 := by
  rw [map_mul,aeval_X]
  apply LinearMap.ext
  intro f
  let g := aeval (D ho hi E) P f
  let c := g.val ⟨t,ht⟩ ⟨p,hp⟩
  have he : g = asField ho hi (constant B E I c) := by
    apply Subtype.ext
    funext r x
    exact constant_range hc hj hP ⟨g,f,rfl⟩ r ⟨t,ht⟩ x ⟨p,hp⟩
  change D ho hi E g = 0
  rw [he,D_const]

def site (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) (x : B) :
    space ho hi E →ₗ[ℝ] (I → ℝ) where
  toFun f t := f.val t x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) (x : B)
open TimeSpace

lemma site_deriv (f : space ho hi E) (r : I) :
    HasDerivAt (extension I (site ho hi E x f)) (site ho hi E x (D ho hi E f) r) (r : ℝ) := by
  obtain ⟨u,hu,rfl⟩ := represent f
  rw [D_apply]
  apply (hu.1.heat _ r.property _ x.property).2.congr_of_eventuallyEq
  filter_upwards [hi.eventually_mem r.property] with y hy
  rw [inside hy];rfl

theorem site_closed : closed (LinearMap.range (site ho hi E x)) := by
  rintro _ ⟨f,rfl⟩
  exact ⟨_,⟨D ho hi E f,rfl⟩,site_deriv ho hi E x f⟩

lemma site_power (f : space ho hi E) (n : ℕ) :
    (((site_closed ho hi E x).D ^ n) ((site ho hi E x).rangeRestrict f)).val =
      site ho hi E x ((D ho hi E ^ n) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    funext r
    apply ((site_closed ho hi E x).derivative _ r).unique
    rw [ih]
    exact site_deriv ho hi E x _ r

theorem site_equation (he : aeval (D ho hi E) P = 0) :
    aeval (site_closed ho hi E x).D P = 0 := by
  apply LinearMap.ext
  rintro ⟨_,f,rfl⟩
  apply Subtype.ext
  change (aeval (site_closed ho hi E x).D P ((site ho hi E x).rangeRestrict f)).val = 0
  have hh : site ho hi E x (aeval (D ho hi E) P f) = 0 := by rw [he,LinearMap.zero_apply,map_zero]
  rw [aeval_eq_sum_range,LinearMap.sum_apply,Submodule.coe_sum]
  simp only [LinearMap.smul_apply,Submodule.coe_smul_of_tower,site_power]
  rw [aeval_eq_sum_range,LinearMap.sum_apply,map_sum] at hh
  simpa only [LinearMap.smul_apply,map_smul] using hh

end Fields
end Heat.Flows
