module

public import Heat.Helmholtz.RootsReal

@[expose] public section

/-! The only unresolved two-root characteristic has zero drift and a defective tangential form. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

def Resonance (X : Model p) :=
  ∃ z, Root X z ∧ off X z ≠ 0 ∧ drift X z = 0 ∧ test X z = 0

def Resolved (X : Model p) (R S : Cube) :=
  ∀ z, Root X z → off X z = 0 → poly R S z = 0

lemma Resonance.positive (hr : Resonance X) (h : System M X) :
    pivot X ^ 2 < coeff X.U 0 0 := by
  obtain ⟨z,hz,hb,_,he⟩ := hr
  have hn := nonreal h hb he
  rw [(hz.elliptic hn).2]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero hn)

lemma one_side (h : System M X) (hk : Kernel X R S)
    (hr : Resolved X R S) (hs : ¬ Resonance X) (hz : Root X z) (hc : drift X z = 0) :
    poly R S z = 0 := by
  by_cases hb : off X z = 0
  · exact hr z hz hb
  exact hz.force hk h (.inl hc) (fun he => hs ⟨z,hz,hb,hc,he⟩)

lemma resolve (h : System M X) (hk : Kernel X R S)
    (hr : Resolved X R S) (hs : ¬ Resonance X) (hz : Root X z)
    (hn : coeff X.U 0 0 ≠ (pivot X)^2) : poly R S z = 0 := by
  by_cases hb : off X z = 0
  · exact hr z hz hb
  by_cases hc : drift X z = 0
  · exact one_side h hk hr hs hz hc
  by_cases hd : drift X (opp X z) = 0
  · have ho := one_side h hk hr hs hz.other hd
    by_cases he : test X z = 0
    · have hu := nonreal h hb he
      have ht : (opp X z).im ≠ 0 := by simpa [opp] using hu
      obtain ⟨rfl,rfl⟩ := poly_nonreal ht ho
      funext i j k
      simp [poly,ten,mat,vec]
    exact hz.force hk h (.inr ho) he
  exact hz.both hk h (hz.distinct hn) hb hc hd

theorem detect (h : System M X) (hk : Kernel X R S)
    (hr : Resolved X R S) (hs : ¬ Resonance X)
    (hn : coeff X.U 0 0 ≠ (pivot X)^2) : R = 0 ∧ S = 0 := by
  obtain ⟨z,hz⟩ := roots X
  exact both_zero (hz.distinct hn) (resolve h hk hr hs hz hn) (resolve h hk hr hs hz.other hn)

end Heat.Helmholtz.Roots
