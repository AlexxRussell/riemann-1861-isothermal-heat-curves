module

public import Heat.Helmholtz.ConstantSource
public import Heat.Helmholtz.InputsOrderLift

@[expose] public section

/-! The regularity guard uses only third spatial jets of the pair. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Null (germs)
open Line (evaluate)
open Realize (Send Transfer)
variable {Ω I : Type} {p : Ω → Point} {o : Point}
  {s : I → Batch p} {φ : Transfer s o}
  {f g : Batch p} {u v : germs o} {a b : Scalar} {μ ν σ c : ℝ}

variable {H : Source p} {y : Fin 4 → ℝ} {n : ℕ}
  {F G : Fin 3 → Batch p}

lemma cross_jet (hf : ∀ i, Jet s n (F i)) (hg : ∀ i, Jet s n (G i)) (i) :
    Jet s n ((F ⨯₃ G) i) := by
  fin_cases i
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

lemma chord_jet (hf : Jet s (n+1) f) (hg : Jet s (n+1) g) (i) :
    Jet s n (chord f g i) := cross_jet (F:=vector f) (G:=vector g) hf.lower hg.lower i

lemma vertical_jet (hf : Jet s (n+1) f) (hg : Jet s (n+1) g)
    (h : ∀ i, Jet s (n+1) (F i)) (i) : Jet s n (vertical f g F i) :=
  Jet.sum fun j => (chord_jet hf hg j).mul ((h i).lower j)

lemma metric_jet (hf : Jet s (n+1) f) (hg : Jet s (n+1) g) (i) :
    Jet s n (metric f g i) := by
  fin_cases i
  · exact hf.gram hf
  · exact hf.gram hg
  exact hg.gram hg

lemma normal_jet (hf : Jet s (n+3) f) (hg : Jet s (n+3) g) (i) :
    Jet s n (normal f g i) := by
  have ha := vertical_jet hf.down hg.down (metric_jet hf hg)
  have hb := vertical_jet hf.down.down hg.down.down ha
  exact cross_jet (F:=A f g) (G:=B f g) (fun j => (ha j).down) hb i

end ConstantMode

end Heat.Helmholtz.Rational
