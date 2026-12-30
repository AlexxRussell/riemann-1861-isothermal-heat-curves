module

public import Heat.Helmholtz.RayDeform
public import Heat.Helmholtz.RaySelected

@[expose] public section

/-! Principal vertical equations supply both conjugate signs of the augmented conic row. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}


open Heat.Helmholtz.Invertible (coefficient coeffA coeffB tr_zero
  vanish_first polarity_small cForm_zero signed_coefficient fibre_small_jet fibre_read extra
  pair_extra axisC sign cForm_mul)
open Line (Layer)
open ScalarJet (GA cvanish)
open Conic (RingC pairing direction)
variable {o : Point} {L H : Fin 3 → germs o} {R : GA o} {S : Invertible.Sheet L} {P : RingC}

lemma probe_coefficient (hh : Layer (n+3) H)
    (hm : Invertible.jet 1 S.m R * Invertible.jet 3 (transport L H S.v S.r) R -
      Invertible.jet 1 S.l R * Invertible.jet 3 (transport L H S.u S.v) R ∈ cvanish o n) :
    coefficient S S R H ∈ cvanish o n := by
  have he := tr_zero.mpr hm
  have ha := vanish_first (G := L) (n := n) (k := 3) (hh.van 0)
  have hb := vanish_first (G := L) (n := n) (k := 3) (hh.van 1)
  rw [transport,transport,Invertible.jet_add,Invertible.jet_add,map_sub,map_mul,map_mul,map_add,map_add,
    Invertible.jet_mul R S.u ha,Invertible.jet_mul R S.v hb,Invertible.jet_mul R S.v ha,Invertible.jet_mul R S.r hb] at he
  rw [←tr_zero]
  simp only [coefficient,coeffA,coeffB,map_add,map_mul,map_sub]
  linear_combination he

lemma probe_extra (hh : Layer (n+3) H) (hm : coefficient S S R H ∈ cvanish o n)
    (b : Bool) (hp : P.natDegree ≤ 2*n) :
    pairing (n+3+1) H (P • extra L (sign b (direction (some (ScalarJet.read o R))))) = 0 := by
  have hz := cForm_zero (polarity_small b hm) P
  have hs (i) : Conic.Sound (n+3+1) (H i) := Conic.sound (hh.van i) (hh.harmonic i)
  obtain ⟨ha,hb⟩ := signed_coefficient S S R b (by simp) (by simp) (by simp)
  rw [coefficient,map_add,map_mul,map_mul,map_add,
    cForm_mul _ (fibre_small_jet (k := 3) (hs 0) _ _ _),
    cForm_mul _ (fibre_small_jet (k := 3) (hs 1) _ _ _),
    fibre_read (k := 3) (hs 0) _ _ _ hp,fibre_read (k := 3) (hs 1) _ _ _ hp,ha,hb] at hz
  rw [pair_extra]
  apply mul_left_cancel₀ S.invert
  rw [mul_zero]
  unfold axisC
  linear_combination hz

end Ray

end Heat.Helmholtz.Rational
