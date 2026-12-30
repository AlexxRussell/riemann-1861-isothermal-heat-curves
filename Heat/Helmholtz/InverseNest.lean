module

public import Heat.Helmholtz.InverseHit

@[expose] public section

/-! Multiple roots are simple roots of the appropriate derivative. Nested incidence transfers persistence to all lower orders. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (test liftRoot derivativeFamily)
variable {p : Point} {z : ℂ} {g : Point → ℂ}
  {F : Point → RingC} {A : Bin p} {ι : Type*} {H : ι → Point → RingC}


variable {G : Point → RingC} {m l : germs p}

lemma nested {T : Point → ℂ → Prop} (h : NearSimple F H p)
    (hn : Nearby T p) (hs : ∀ y w, T y w → hit F H y w)
    (hk : ∀ z, hit F H p z → (F p).derivative.eval z = 0 → T p z) :
    Nearby (hit F H) p := by
  intro z hz
  by_cases hd : (F p).derivative.eval z = 0
  · intro J hj
    apply mem_of_superset (hn z (hk z hz hd) J hj)
    apply closure_mono
    rintro y ⟨w,hw,he⟩
    exact ⟨w,hw,hs _ _ he⟩
  exact h z hz hd

def doubleAux (F G : Point → RingC) (b : Bool) := if b then F else G

def tripleAux (F G : Point → RingC) (b : Option Bool) :=
  match b with
  | none => derivativeFamily F
  | some b => doubleAux F G b

lemma persist_full (ht : Tracks p F (bend m l))
    (hne : (bend m l).map (read p) ≠ 0)
    (h₀ : NearSimple F (fun _ : Unit => G) p)
    (h₁ : NearSimple (derivativeFamily F) (doubleAux F G) p)
    (h₂ : NearSimple (derivativeFamily (derivativeFamily F)) (tripleAux F G) p) :
    Persistent F G p := by
  have e₂ : Nearby (tripleHit F G) p := by
    intro z hz
    apply h₂ z hz
    change (F p).derivative.derivative.derivative.eval z ≠ 0
    rw [←ht.read_eq]
    exact last_derivative hne (by rw [ht.read_eq]; exact hz.2 (some true))
      (by rw [ht.read_eq]; exact hz.2 none) (by rw [ht.read_eq]; exact hz.1)
  have e₁ : Nearby (doubleHit F G) p := by
    apply nested h₁ e₂
    · exact fun _ _ h => ⟨h.2 none,fun i => h.2 (some i)⟩
    intro z hz hd
    refine ⟨hd,?_⟩
    rintro (_|i)
    · exact hz.1
    exact hz.2 i
  refine ⟨nested h₀ e₁ ?_ ?_,e₁,e₂⟩
  · exact fun _ _ h => ⟨h.2 true,fun _ => h.2 false⟩
  intro z hz hd
  refine ⟨hd,?_⟩
  rintro (_|_)
  · exact hz.2 ()
  exact hz.1

lemma Tracked.deriv (h : Tracked F p) : Tracked (derivativeFamily F) p := by
  obtain ⟨A,hA⟩ := h
  exact ⟨_,hA.deriv⟩

theorem persist_patch (F G : Point → RingC) :
    ∀ᶠ x in residual Point, (∀ᶠ y in 𝓝 x, Tracked F y) → Tracked G x →
      ∀ᶠ y in 𝓝 x, ∀ m l : germs y, Tracks y F (bend m l) →
        (bend m l).map (read y) ≠ 0 → Persistent F G y := by
  filter_upwards [near_simple F (fun _ : Unit => G),
    near_simple (derivativeFamily F) (doubleAux F G),
    near_simple (derivativeFamily (derivativeFamily F)) (tripleAux F G)]
      with x h₀ h₁ h₂ hf hg
  have hd := hf.mono (fun _ hy => hy.deriv)
  have he := hd.mono (fun _ hy => hy.deriv)
  have hm (b : Bool) : Tracked (doubleAux F G b) x := by
    cases b
    · exact hg
    exact hf.self_of_nhds
  have hn (i : Option Bool) : Tracked (tripleAux F G i) x := by
    cases i
    · exact hd.self_of_nhds
    exact hm _
  filter_upwards [h₀ hf (fun _ => hg),h₁ hd hm,h₂ he hn] with y h k j _ _ ht hi
  exact persist_full ht hi h k j

end Heat.Helmholtz.Invertible
