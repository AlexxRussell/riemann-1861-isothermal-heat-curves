module

public import Heat.Helmholtz.StiffSeed
public import Heat.Helmholtz.HessianClass

@[expose] public section

/-! Both scalar orientations of a globally fixed Hessian direction have finite atlases on dense open sets. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}

open Realize (Send Transfer)
variable {φ : Transfer s o} {T : Slot → germs o} {y : Slot → ℝ}

open Null (atPoint)
open Fiber.Envelope (shear_ana)
open Metric (ball)
variable {a b' c l : Scalar} {S : Cylinder.Spec} {G : ℝ → ℝ} {U : Set Point} {ε : ℝ}


variable {μ ν σ : ℝ}

def Covered (U : Set Point) (a b c : Scalar) (μ ν σ : ℝ) :=
  ∃! p : ℝ × ℝ,
    let S : Cylinder.Spec := ⟨μ,ν,σ,p.1,p.2⟩
    Cylinder.Charts U a b c S ∧ Generic U (Includes S a b c) ∧
      Generic U (Includes S.flip c b a)

lemma included (ho : IsOpen U) (hc : IsPreconnected U)
    (ht : Triple U a b' c S.μ S.ν S.σ) (hr : RankCase U a b' c 3)
    (hd : Generic U (ScalarJet.Controls U S a b' c)) : Generic U (Includes S a b' c) := by
  apply (hd.and (Ray.generic_ordinary ho hc ht hr)).imp
  exact fun x hx h => covers (Reg.eigen_analytic ho ht.first x hx)
    (Reg.eigen_analytic ho ht.second x hx) (Reg.eigen_analytic ho ht.third x hx)
    ht.distinct h.2 h.1

lemma flipped (ho : IsOpen U) (hc : IsPreconnected U)
    (ht : Triple U a b' c μ ν σ) (hr : RankCase U a b' c 3) :
    RankCase U c b' a 3 :=
  ⟨⟨hr.1.2.2,hr.1.2.1,hr.1.1⟩,⟨Cylinder.active_swap hr.2.1.2.1,
    Cylinder.active_swap hr.2.1.1,Cylinder.active_swap hr.2.1.2.2⟩,
    (rank_permutations ht ho hc).2.2.2.2.symm.trans hr.2.2⟩

lemma swapped (ho : IsOpen U) (hc : IsPreconnected U)
    (ht : Triple U a b' c μ ν σ) (hr : RankCase U a b' c 3) :
    RankCase U b' a c 3 :=
  ⟨⟨hr.1.2.1,hr.1.1,hr.1.2.2⟩,⟨Cylinder.active_swap hr.2.1.1,
    Cylinder.active_swap hr.2.1.2.2,Cylinder.active_swap hr.2.1.2.1⟩,
    (rank_permutations ht ho hc).2.1.symm.trans hr.2.2⟩

lemma cover (ho : IsOpen U) (hc : IsPreconnected U)
    (ht : Triple U a b' c μ ν σ) (hr : RankCase U a b' c 3)
    (hd : ScalarJet.Determined U a b' c μ ν σ) : Covered U a b' c μ ν σ := by
  obtain ⟨y,⟨h,h₁,h₂⟩,_⟩ := hd
  let S : Cylinder.Spec := ⟨μ,ν,σ,y.1,y.2⟩
  refine ⟨y,⟨h,included (S:=S) ho hc ht hr h₁,
    included (S:=S.flip) ho hc (swapTriple (rotateTriple ht)) (flipped ho hc ht hr) h₂⟩,?_⟩
  intro z hz
  obtain ⟨x,hx,ha⟩ := hr.2.1.1
  obtain ⟨he,hf⟩ := Cylinder.uniqueness ht ho hc hx ha hr.1.2.2 hz.1.coefficient h.coefficient
  exact Prod.ext he hf

theorem coverage (ho : IsOpen U) (hc : IsPreconnected U)
    (ht : Triple U a b' c μ ν σ) (hr : RankCase U a b' c 3)
    (hf : Heat.Helmholtz.Branch.SingularFixed U a b') :
    Covered U a b' c μ ν σ ∨ Covered U b' a c ν μ σ := by
  rcases ScalarJet.fixed_global ht ho hc hr hf.1 hf.2 with hd|hd
  · exact Or.inl (cover ho hc ht hr hd)
  exact Or.inr (cover ho hc (swapTriple ht) (swapped ho hc ht hr) hd)

end Stiff

end Heat.Helmholtz.Rational
