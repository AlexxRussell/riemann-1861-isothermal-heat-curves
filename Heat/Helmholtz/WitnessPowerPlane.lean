module

public import Heat.Helmholtz.WitnessPowerFamily

@[expose] public section

/-! Directional data on y=0. The full three-dimensional tangent stays in this plane. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

variable {k : ℕ} {F P Q T : Scalar}


def plane : Set Point := {x | x 1 = 0}

structure Data where
  u : Scalar
  v : Scalar
  ux : Scalar
  vz : Scalar
  l : Scalar
  X : Scalar
  Y : Scalar

namespace Data

variable (d : Data)

def W (p : Point) : Point := ![d.v p,0,-d.u p]
def s (p : Point) := d.ux p - d.vz p
def M (k : ℕ) (p : Point) := d.v p * d.ux p - d.u p * (k*d.v p + d.l p)
def N (p : Point) := d.v p * d.l p - d.u p * d.vz p
def J (k : ℕ) (p : Point) := k*d.v p^3 + d.u p*d.v p*d.s p + (d.v p^2 - d.u p^2)*d.l p
def WJ (k : ℕ) (p : Point) :=
  3*k*d.v p^2*d.N p + (d.M k p*d.v p + d.u p*d.N p)*d.s p + d.u p*d.v p*d.X p +
  2*(d.v p*d.N p-d.u p*d.M k p)*d.l p + (d.v p^2-d.u p^2)*d.Y p
def minor (k : ℕ) (p : Point) :=
  d.v p*d.WJ k p - d.N p*d.J k p + (2*k-2:ℝ)*d.v p^2*d.J k p

end Data

structure Tracks (d : Data) (k : ℕ) (F P Q T : Scalar) : Prop where
  restrict : ∀ p ∈ plane, k * F p + P p = d.u p ∧ Q p = 0 ∧ T p = d.v p
  du : Along d.W d.u (d.M k)
  dv : Along d.W d.v d.N
  ds : Along d.W d.s d.X
  dl : Along d.W d.l d.Y

variable {d : Data}

lemma Profile.slice (h : Profile k F P Q T) (hd : Tracks d k F P Q T) :
    Slice plane A (B k F) d.W (E (k+1)) := by
  refine ⟨fun p => Reg.eigen_analytic isOpen_univ (Flows.Cubic.mode_A.onSet _) p (mem_univ _),
    fun p => Reg.eigen_analytic isOpen_univ (h.second.onSet _) p (mem_univ _),
    fun p => Reg.eigen_analytic isOpen_univ ((E_mode _).onSet _) p (mem_univ _),?_,?_⟩
  · intro p hp
    obtain ⟨hu,hq,hv⟩ := hd.restrict p hp
    rw [tangent,Flows.Cubic.dA.grad,h.gradient_B,hu,hq,hv,cross_apply]
    change p 1 = 0 at hp
    funext i
    fin_cases i <;> simp [Flows.Cubic.A,E,hp,Data.W,pow_succ] <;> ring
  intro p hp t
  change p 1 = 0 at hp
  change p 1 + t * 0 = 0
  rw [hp,mul_zero,add_zero]

end Power

end Heat.Helmholtz.Witness
