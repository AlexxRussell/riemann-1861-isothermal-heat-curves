module

public import Heat.Helmholtz.ReducedState

@[expose] public section

/-! Recover the omitted profile pivot from the equation and the derivative that vanishes identically. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}

lemma speed (X : Collection p) : Good (readAt p) (gram X.a X.a) := by
  intro x
  let v (i) := readAt p x (d i X.a)
  have hh (g : Batch p) : readAt p x (gram X.a g) =
      v ⬝ᵥ (fun i => readAt p x (d i g)) := by
    simp only [gram,vector,v,dotProduct,map_sum,map_mul]
  have hn : v ≠ 0 := by
    intro hz
    apply X.regular x
    rw [map_sub,map_mul,map_mul,hh,hh,hz,zero_dotProduct,zero_dotProduct,zero_mul,zero_mul,sub_zero]
  rw [hh]
  exact (dot_pos hn).ne'

variable {H : Family p}

lemma partials (ha : Jet s 2 H.X.a) (hb : Jet s 2 H.X.b)
    {i j : ℕ} (hf : H.F i j = 0) :
    Known (readAt p) s (H.F (i+1) j) ∧ Known (readAt p) s (H.F i (j+1)) := by
  apply pull_row ha.down hb.down
  intro k
  rw [←H.mode.chart,hf,d_zero]
  exact Known.zero

lemma recover (ha : Jet s 2 H.X.a) (hb : Jet s 2 H.X.b)
    (hσ : Known (readAt p) s (const p H.σ))
    (hf : Known (readAt p) s (H.F 0 0))
    (hl : Known (readAt p) s (H.F 1 0))
    (hr : Known (readAt p) s (H.F 0 1))
    (hz : H.F 1 0 = 0 ∨ H.F 0 1 = 0) :
    Known (readAt p) s (H.F 2 0) ∧ Known (readAt p) s (H.F 1 1) := by
  rcases hz with h|h
  · exact partials ha hb h
  obtain ⟨hm,hn⟩ := partials ha hb h
  refine ⟨(ha.down.gram ha.down).base.cancel (speed H.X) ?_,hm⟩
  have he := H.mode.chart.lap.symm.trans H.mode.eigen
  rw [show gram H.X.a H.X.a * H.F 2 0 = const p H.σ * H.F 0 0 -
      (H.F 1 0*lap H.X.a + H.F 0 1*lap H.X.b) -
      2*H.F 1 1*gram H.X.a H.X.b - H.F 0 2*gram H.X.b H.X.b by linear_combination he]
  exact (((hσ.mul hf).sub ((hl.mul (jet_lap ha)).add (hr.mul (jet_lap hb)))).sub
    ((Known.two.mul hm).mul (ha.down.gram hb.down).base)).sub (hn.mul (hb.down.gram hb.down).base)

end Reduced

end Heat.Helmholtz.Rational
