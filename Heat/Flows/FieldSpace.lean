module

public import Heat.Flows.FixedResponse

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

lemma linear (ho : IsOpen B) (hi : IsOpen I) (hu : solves B E I u)
    (hv : solves B E I v) (r s : ℝ) : solves B E I (fun t x => r*u t x + s*v t x) := by
  refine ⟨⟨Fixed.combine hu.1.heat hv.1.heat r s,?_,?_,?_⟩,?_⟩
  · intro t ht x hx
    exact ((hu.1.field _ ht _ hx).const_mul r).add ((hv.1.field _ ht _ hx).const_mul s)
  · intro t ht x hx i
    apply (((hu.1.grad _ ht _ hx i).const_mul r).add ((hv.1.grad _ ht _ hx i).const_mul s)).congr
    filter_upwards [(hi.prod ho).eventually_mem (show (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩)] with y hy
    simpa only [add_zero,Pi.add_apply] using (coord_affine
      ((hu.1.heat _ hy.1 _ hy.2).1.differentiableAt (by decide))
      ((hv.1.heat _ hy.1 _ hy.2).1.differentiableAt (by decide)) r s 0 i).symm
  · intro t ht x hx
    apply (((hu.1.lap _ ht _ hx).const_mul r).add ((hv.1.lap _ ht _ hx).const_mul s)).congr
    filter_upwards [(hi.prod ho).eventually_mem (show (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩)] with y hy
    simpa only [add_zero,Pi.add_apply] using (lap_affine (hu.1.heat _ hy.1 _ hy.2).1
      (hv.1.heat _ hy.1 _ hy.2).1 r s 0).symm
  intro t ht x hx y hy he
  dsimp only
  rw [hu.2 _ ht _ hx _ hy he,hv.2 _ ht _ hx _ hy he]

lemma constant (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (r : ℝ) :
    solves B E I (fun _ _ => r) := by
  refine ⟨⟨?_,fun _ _ _ _ => continuousAt_const,?_,?_⟩,fun _ _ _ _ _ _ _ => rfl⟩
  · intro t _ x _
    exact ⟨contDiffAt_const,by simpa [laplacian,coordinate] using hasDerivAt_const t r⟩
  · intro t ht x hx i
    simp [coordinate]
    exact continuousAt_const
  intro t ht x hx
  simp [laplacian,coordinate]
  exact continuousAt_const

/-- The solutions as functions on the actual space-time domain. -/
def space (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) :
    Submodule ℝ (I → B → ℝ) where
  carrier := {z | ∃ u, solves B E I u ∧ onDomain B I u = z}
  zero_mem' := ⟨_,constant B E I 0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨_,linear ho hi hu hv 1 1,funext fun t => funext fun x =>
      congrArg₂ (· + ·) (one_mul (u t x)) (one_mul (v t x))⟩
  smul_mem' := by
    rintro c _ ⟨u,hu,rfl⟩
    refine ⟨_,linear ho hi hu hu c 0,?_⟩
    funext t x
    change c*u t x + 0*u t x = c*u t x
    ring

def asField (ho : IsOpen B) (hi : IsOpen I) (hu : solves B E I u) : space ho hi E :=
  ⟨_,u,hu,rfl⟩

theorem represent (f : space ho hi E) :
    ∃ u, ∃ hu : solves B E I u, f = asField ho hi hu := by
  obtain ⟨u,hu,he⟩ := f.property
  exact ⟨u,hu,Subtype.ext he.symm⟩

theorem mem_iff : onDomain B I u ∈ space ho hi E ↔ solves B E I u := by
  constructor
  · rintro ⟨v,hv,hv'⟩
    have he := restrict_eq.mp hv'.symm
    exact ⟨he.classical ho hi hv.1,fun s hs x hx y hy hw =>
      (he s hs hx).trans ((hv.2 _ hs _ hx _ hy hw).trans (he s hs hy).symm)⟩
  exact fun hu => ⟨u,hu,rfl⟩

end Fields
end Heat.Flows
