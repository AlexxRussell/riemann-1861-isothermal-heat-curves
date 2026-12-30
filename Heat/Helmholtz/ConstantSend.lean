module

public import Heat.Helmholtz.ConstantVolume

@[expose] public section

/-! The vanishing volume identity is preserved by every chart specialization. -/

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

lemma send_metric (hf : Send φ f u) (hg : Send φ g v) (i) :
    Send φ (metric f g i) (Singular.gramVec u v i) := by
  fin_cases i
  · exact hf.gram hf
  · exact hf.gram hg
  exact hg.gram hg

lemma send_vertical (hf : Send φ f u) (hg : Send φ g v)
    {H : Fin 3 → Batch p} {X : Fin 3 → germs o} (h : ∀ i, Send φ (H i) (X i)) (i) :
    Send φ (vertical f g H i) (Umbilic.transport (Singular.direction u v) X i) :=
  hf.vertical hg (h i)

lemma send_cross {F G : Fin 3 → Batch p} {U V : Fin 3 → germs o}
    (hf : ∀ i, Send φ (F i) (U i)) (hg : ∀ i, Send φ (G i) (V i)) (i) :
    Send φ ((F ⨯₃ G) i) ((U ⨯₃ V) i) := by
  fin_cases i
  · exact ((hf 1).mul (hg 2)).sub ((hf 2).mul (hg 1))
  · exact ((hf 2).mul (hg 0)).sub ((hf 0).mul (hg 2))
  exact ((hf 0).mul (hg 1)).sub ((hf 1).mul (hg 0))

lemma send_volume (hf : Send φ f u) (hg : Send φ g v) :
    Send φ (torsion f g) (volume u v) := by
  have ha := send_vertical hf hg (send_metric hf hg)
  have hb := send_vertical hf hg ha
  have hc := send_vertical hf hg hb
  exact Send.sum fun j => (send_cross ha hb j).mul (hc j)

end ConstantMode

end Heat.Helmholtz.Rational
