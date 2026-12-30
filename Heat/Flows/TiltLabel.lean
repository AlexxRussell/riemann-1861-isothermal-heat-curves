module

public import Heat.Flows.TrackWitness

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}

open FiniteHeat Reduced
variable {T : Set Point}


namespace Tilt

variable {r : ℝ} {q : Labels}

def label (r : ℝ) (a b : Scalar) : Scalar := fun z => r*a z+b z

def change (r : ℝ) (q : Labels) : Labels := ![q 0, r*q 0 + q 1]

def symbol (r : ℝ) (A : Labels → Point) : Labels → Point :=
  gramAction 1 0 r 1 ∘ A ∘ change (-r)

def rates (r : ℝ) (W : Labels → Labels) : Labels → Labels :=
  change r ∘ W ∘ change (-r)

lemma units (r : ℝ) : (1:ℝ)*1 - 0*r ≠ 0 := by simp

lemma change_pair (r : ℝ) (a b : Scalar) (x : Point) :
    change r (pair a b x) = pair a (label r a b) x := rfl

lemma invert (r : ℝ) (q : Labels) : change (-r) (change r q) = q := by
  funext i
  fin_cases i
  · rfl
  change -r*q 0 + (r*q 0 + q 1) = q 1
  ring

lemma symbol_pair (r : ℝ) (A : Labels → Point) (a b : Scalar) (x : Point) :
    symbol r A (pair a (label r a b) x) = gramAction 1 0 r 1 (A (pair a b x)) := by
  rw [symbol,Function.comp_apply,Function.comp_apply,← change_pair,invert]

lemma rates_pair (r : ℝ) (W : Labels → Labels) (a b : Scalar) (x : Point) :
    rates r W (pair a (label r a b) x) = change r (W (pair a b x)) := by
  rw [rates,Function.comp_apply,Function.comp_apply,← change_pair,invert]

lemma fiber (r : ℝ) (a b : Scalar) (B : Set Point) (x : Point) :
    fibre a (label r a b) B x = fibre a b B x := by
  ext y
  simp only [fibre,label,mem_ofPred_eq]
  constructor
  · rintro ⟨hy,he,hw⟩
    rw [he] at hw
    exact ⟨hy,he,add_left_cancel hw⟩
  rintro ⟨hy,he,hw⟩
  exact ⟨hy,he,by rw [he,hw]⟩

lemma transfer (h : Transfer B U a b f g) (r : ℝ) :
    Transfer B U a b f (label r f g) := by
  intro T ht E he
  have hh := h T ht E he
  constructor
  · intro x hx y hy e
    unfold arcs arc at e
    rw [fiber] at e
    exact hh.lower _ hx _ hy e
  intro x hx y hy e
  exact congrArg (change r) (hh.upper _ hx _ hy e)

end Tilt
end Snapshot
end Heat.Flows
