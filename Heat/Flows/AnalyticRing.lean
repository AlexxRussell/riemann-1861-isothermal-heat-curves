module

public import Heat.Flows.FixedOptimal
public import Heat.Flows.QuotientRule

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

structure Region where
  space : Set Point
  dom : IsOpen space
  conn : IsPreconnected space
  inhabited : space.Nonempty

def functions (U : Region) : Subalgebra ℝ (U.space → ℝ) where
  carrier := {z | ∃ f : Scalar, AnalyticOnNhd ℝ f U.space ∧ view U.space f = z}
  zero_mem' := ⟨0,fun _ _ => analyticAt_const,rfl⟩
  one_mem' := ⟨1,fun _ _ => analyticAt_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f+g,fun _ hx => (hf _ hx).add (hg _ hx),rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨f*g,fun _ hx => (hf _ hx).mul (hg _ hx),rfl⟩
  algebraMap_mem' r := ⟨fun _ => r,fun _ _ => analyticAt_const,rfl⟩

abbrev RingOf (U : Region) := ↥(functions U)

variable {U : Region} {f g : Scalar} {x : Point}

def ambient (v : RingOf U) := extend U.space v.val

lemma at_mem (v : RingOf U) (hx : x ∈ U.space) : ambient v x = v.val ⟨x,hx⟩ :=
  extend_mem _ hx

theorem analytic (v : RingOf U) : AnalyticOnNhd ℝ (ambient v) U.space := by
  obtain ⟨f,hf,he⟩ := v.property
  intro x hx
  apply (hf x hx).congr
  filter_upwards [U.dom.eventually_mem hx] with y hy
  rw [at_mem v hy,←he]
  rfl

def restrict (U : Region) (hf : AnalyticOnNhd ℝ f U.space) : RingOf U :=
  ⟨view U.space f,⟨f,hf,rfl⟩⟩

lemma ambient_germ (hf : AnalyticOnNhd ℝ f U.space) (hx : x ∈ U.space) :
    ambient (restrict U hf) =ᶠ[𝓝 x] f :=
  (U.dom.eventually_mem hx).mono fun _ hy => at_mem _ hy

lemma nonvanishing {v : RingOf U} (h : v ≠ 0) : ∃ x : U.space, v.val x ≠ 0 := by
  by_contra! hh
  exact h (Subtype.ext (funext hh))

instance domain (U : Region) : IsDomain (RingOf U) := by
  apply (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr
  constructor
  · constructor
    intro v w he
    by_cases h : v = 0
    · exact Or.inl h
    right
    obtain ⟨x,hx⟩ := nonvanishing h
    have hv : ambient v x ≠ 0 := by rw [at_mem _ x.property]; exact hx
    have hw : ambient w =ᶠ[𝓝 (x : Point)] fun _ => (0 : ℝ) := by
      filter_upwards [U.dom.eventually_mem x.property,
        (analytic v _ x.property).continuousAt.eventually_ne hv] with y hy hn
      have hh : ambient v y * ambient w y = 0 := by
        rw [at_mem _ hy,at_mem _ hy]
        exact congrArg (fun u : RingOf U => u.val ⟨y,hy⟩) he
      exact (mul_eq_zero.mp hh).resolve_left hn
    have he' := (analytic w).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) U.conn x.property hw
    apply Subtype.ext
    funext y
    exact (at_mem w y.property).symm.trans (he' y.property)
  obtain ⟨x,hx⟩ := U.inhabited
  exact ⟨0,1,fun he => zero_ne_one (α := ℝ) (congrArg (fun u : RingOf U => u.val ⟨x,hx⟩) he)⟩

def embed (U : Region) (K : Type) [Field K] [Algebra (RingOf U) K] : RingOf U →+* K :=
  algebraMap _ _

theorem injective (U : Region) (K : Type) [Field K] [Algebra (RingOf U) K]
    [IsFractionRing (RingOf U) K] : Function.Injective (embed U K) :=
  IsFractionRing.injective _ _

def realMap (U : Region) (K : Type) [Field K] [Algebra (RingOf U) K] : ℝ →+* K :=
  (embed U K).comp (algebraMap ℝ (RingOf U))

end SpatialField
end Heat.Flows
