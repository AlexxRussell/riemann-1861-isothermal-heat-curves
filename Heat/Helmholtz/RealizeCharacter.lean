module

public import Heat.Helmholtz.RealizeHom

@[expose] public section

/-! The possible marked values are exactly the real zeros of finitely many polynomial relations. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

open Null (germs atPoint)
open Line (evaluate grad)
variable {o : Point} {F : Scalar} {f g : germs o}

def Compatible (s : I → A) (x : I → ℝ) := ∀ q, applyAt s q = 0 → applyAt x q = 0

lemma finite_test [Finite I] (s : I → A) :
    ∃ P : Finset (Poly I), ∀ x, Compatible s x ↔ ∀ q ∈ P, applyAt x q = 0 := by
  classical
  obtain ⟨P,hP⟩ : (RingHom.ker (applyAt s)).FG := IsNoetherian.noetherian _
  refine ⟨P,fun x => ⟨fun h q hq => h q ?_,fun h q hq => ?_⟩⟩
  · apply RingHom.mem_ker.mp
    rw [←hP]
    exact Submodule.subset_span hq
  have ht : RingHom.ker (applyAt s) ≤ RingHom.ker (applyAt x) := by
    rw [←hP]
    exact Submodule.span_le.mpr fun f hf => RingHom.mem_ker.mpr (h f hf)
  exact RingHom.mem_ker.mp (ht (RingHom.mem_ker.mpr hq))

lemma Compatible.lift {x : I → ℝ} (hx : Compatible s x) (hg : Generates s) :
    ∃ χ : A →+* ℝ, ∀ i, χ (s i) = x i := by
  classical
  unfold Generates Function.Surjective at hg
  choose r hr using hg
  let χ : A → ℝ := fun a => applyAt x (r a)
  have he (a : A) (q : Poly I) (h : applyAt s q = a) : χ a = applyAt x q := by
    have hh := hx (r a - q) (by rw [map_sub,h,hr,sub_self])
    exact sub_eq_zero.mp (by rwa [map_sub] at hh)
  let ψ : A →+* ℝ := {
    toFun := χ
    map_zero' := (he _ 0 (map_zero _)).trans (map_zero _)
    map_one' := (he _ 1 (map_one _)).trans (map_one _)
    map_add' := fun a b =>
      (he _ (r a+r b) (by rw [map_add,hr,hr])).trans (map_add _ _ _)
    map_mul' := fun a b =>
      (he _ (r a*r b) (by rw [map_mul,hr,hr])).trans (map_mul _ _ _) }
  exact ⟨ψ,fun i => (he _ (MvPolynomial.X i) (applyAt_X _ _)).trans (applyAt_X _ _)⟩

end Realize

end Heat.Helmholtz.Rational
