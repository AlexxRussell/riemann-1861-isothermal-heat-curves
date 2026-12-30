module

public import Heat.Helmholtz.RayAtlas
public import Heat.Helmholtz.ConicPropagation

@[expose] public section

/-! The rational reconstruction applies generically throughout a connected class-five domain given a single decisive mark. The moving rank-one branch always supplies one. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

variable {D : Source p} {φ : Transfer s o}
  {U : Fin 3 → germs o} {a b c : germs o} {T : Coordinate n → germs o}

variable {A B C : Scalar} {μ ν σ : ℝ} {S : Set Point}

lemma generic_ordinary (ho : IsOpen S) (hc : IsPreconnected S)
    (ht : Triple S A B C μ ν σ) (hr : RankCase S A B C 3) : Generic S (Ordinary A B C) := by
  have hn := (rank_tests ht ho hc hr.1.2.2 hr.2.1.1).2.2.mp hr.2.2
  have hw := generic_nonzero ho hc (f:=wedge A B) (fun x hx =>
    anaWedge (Reg.eigen_analytic ho ht.first x hx) (Reg.eigen_analytic ho ht.second x hx)) hn
  apply ((generic_simultaneous ht ho hc).and hw).imp
  rintro x _ ⟨⟨_,ha,hb,hd⟩,hw⟩
  exact ⟨(ha hr.2.1.1).1,(hb hr.2.1.2.1).1,(hd hr.2.1.2.2).1,hw⟩

def Covered (ho : IsOpen S) (ht : Triple S A B C μ ν σ) (o : Point) :=
  ∃ hp : o ∈ S, ∃ hr : Ordinary A B C o, ∃ r : Decided, r.val = ofTriple ho hp ht hr

theorem coverage (ho : IsOpen S) (hc : IsPreconnected S) (ht : Triple S A B C μ ν σ)
    (hr : RankCase S A B C 3) (hp : o ∈ S) (hd : Conic.Decisive (Line.input ho hp ht)) :
    Generic S (Covered ho ht) := by
  apply ((generic_ordinary ho hc ht hr).and (Conic.propagate ho hc ht hp hd)).imp
  exact fun _ hx h => ⟨hx,h.1,⟨ofTriple ho hx ht h.1,h.2 hx⟩,rfl⟩

theorem moving (ho : IsOpen S) (hc : IsPreconnected S) (ht : Triple S A B C μ ν σ)
    (hr : RankCase S A B C 3) (hp : o ∈ S) (hm : Umbilic.MovingAt A B C o) :
    Generic S (Covered ho ht) := by
  obtain ⟨p,hp,hd⟩ := Umbilic.some_seed ht ho hc hr hp hm
  exact coverage ho hc ht hr hp hd.projective.decisive

end Ray

end Heat.Helmholtz.Rational
