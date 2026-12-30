module

public import Heat.Helmholtz.InverseEdge

@[expose] public section

/-! Persisting off-horizontal roots can be selected by at most two parameter derivatives of the original cubic. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


open ScalarJet (axisFactor triple_factor derivativeFamily)

variable {p : Point} {z : ℂ} {m l : germs p} {P : RingC}

lemma fourth_factor (h0 : P.eval z = 0) (h1 : P.derivative.eval z = 0)
    (h2 : P.derivative.derivative.eval z = 0)
    (h3 : P.derivative.derivative.derivative.eval z = 0) :
    (axisFactor z)^4 ∣ P := by
  obtain ⟨R,hR⟩ := triple_factor h0 h1 h2
  have he : ((axisFactor z)^3 * R).derivative.derivative.derivative.eval z = 6*R.eval z := by
    rw [pow_succ,pow_two]
    simp [axisFactor,derivative_mul]
    ring_nf
    simp
  rw [hR,he] at h3
  obtain ⟨S,hS⟩ := dvd_iff_isRoot.mpr ((mul_eq_zero.mp h3).resolve_left (by norm_num))
  exact ⟨S,by rw [hR,hS,axisFactor]; ring⟩

lemma last_derivative (hn : (bend m l).map (read p) ≠ 0)
    (h0 : ((bend m l).map (read p)).eval z = 0)
    (h1 : ((bend m l).map (read p)).derivative.eval z = 0)
    (h2 : ((bend m l).map (read p)).derivative.derivative.eval z = 0) :
    ((bend m l).map (read p)).derivative.derivative.derivative.eval z ≠ 0 :=
  fun h3 => symmetric_not_four (symmetric_six _ _) hn (bend_degree _ _) _
    (fourth_factor h0 h1 h2 h3)

structure Root (m l : germs p) (z : ℂ) (w : GA p) : Prop where
  value : read p w = z
  base : (bend m l).eval w = 0
  next : (order m l 1).eval w = 0
  first : ((bend m l).map (read p)).derivative.eval z = 0 →
    (bend m l).derivative.eval w = 0
  second : ((bend m l).map (read p)).derivative.eval z = 0 →
    ((bend m l).map (read p)).derivative.derivative.eval z = 0 →
    (bend m l).derivative.derivative.eval w = 0

def doubleHit (F G : Point → RingC) :=
  hit (derivativeFamily F) (fun b : Bool => if b then F else G)

def tripleHit (F G : Point → RingC) :=
  hit (derivativeFamily (derivativeFamily F))
    (fun b : Option Bool => match b with
      | none => derivativeFamily F
      | some c => if c then F else G)

def Persistent (F G : Point → RingC) (p : Point) :=
  Nearby (hit F (fun _ : Unit => G)) p ∧ Nearby (doubleHit F G) p ∧
    Nearby (tripleHit F G) p

lemma persistent (F G : Point → RingC) :
    ∀ᶠ p in residual Point, Persistent F G p :=
  (nearby _).and ((nearby _).and (nearby _))

variable {F G : Point → RingC}

theorem select (h : Tracks p F (bend m l)) (k : Tracks p G (order m l 1))
    (hc : Persistent F G p) (hn : (bend m l).map (read p) ≠ 0)
    (hf : (F p).eval z = 0) (hg : (G p).eval z = 0) :
    ∃ w, Root m l z w := by
  have hq := h.read_eq
  by_cases h1 : (F p).derivative.eval z = 0
  · by_cases h2 : (F p).derivative.derivative.eval z = 0
    · have h3 : (F p).derivative.derivative.derivative.eval z ≠ 0 := by
        rw [←hq]
        exact last_derivative hn (by rwa [hq]) (by rwa [hq]) (by rwa [hq])
      have ht : tripleHit F G p z := by
        refine ⟨h2,?_⟩
        rintro (_|(_|_))
        · exact h1
        · exact hg
        exact hf
      let D : Option Bool → Bin p
        | none => (bend m l).derivative
        | some true => bend m l
        | some false => order m l 1
      obtain ⟨w,hw,he,hg⟩ := h.deriv.deriv.choose (D := D)
        (H := fun b : Option Bool => match b with
          | none => derivativeFamily F
          | some c => if c then F else G)
        (by rintro (_|(_|_)); exact h.deriv; exact k; exact h) hc.2.2 ht h3
      exact ⟨w,hw,hg (some true),hg (some false),fun _ => hg none,fun _ _ => he⟩
    have ht : doubleHit F G p z := ⟨h1,by rintro (_|_); exact hg; exact hf⟩
    obtain ⟨w,hw,he,hg⟩ := h.deriv.choose
      (D := fun b : Bool => if b then bend m l else order m l 1)
      (H := fun b : Bool => if b then F else G)
      (by rintro (_|_); exact k; exact h) hc.2.1 ht h2
    exact ⟨w,hw,hg true,hg false,fun _ => he,fun _ hh => (h2 (hq ▸ hh)).elim⟩
  obtain ⟨w,hw,he,hh⟩ := h.choose (fun _ : Unit => k) hc.1 (z := z) ⟨hf,fun _ => hg⟩ h1
  exact ⟨w,hw,he,hh (),fun hh => (h1 (hq ▸ hh)).elim,fun hh _ => (h1 (hq ▸ hh)).elim⟩

end Heat.Helmholtz.Invertible
