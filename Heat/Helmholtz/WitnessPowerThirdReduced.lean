module

public import Heat.Helmholtz.WitnessPowerThirdSpeeds

@[expose] public section

/-! The second omitted stratum has pair rank exactly two on every nonempty open set. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

def rates (p : Point) : Point := ![1,-3*A p,18*A p^2+6*second a p]

lemma straight (h : reduced a) (p : Point) (i : Fin 3) :
    first A (second a) p i = rate a p * rates a p i ∧
    Helmholtz.second A (second a) p i = adv (field a) (rate a) p * rates a p i := by
  have hs := Slice.all anaA (anaB a)
  fin_cases i
  · exact straight_entry hs (speed₀ a)
      (((along_A a).sq.add (along_E a)).change (fun p => by ring))
      (Along.const _ 1) (along_rate a) p
  · have hr : Along (field a) (fun p => -3*A p) (fun _ => 0) :=
      ((along_A a).times (-3)).change fun _ => by ring
    exact straight_entry hs (speed₁ a h)
      (((((along_A a).times 2).mul (along_B a)).add ((along_E a).mul hr)).change
        (fun p => by ring)) hr (along_rate a) p
  have hr : Along (field a) (fun p => 18*A p^2+6*second a p) (fun _ => 0) :=
    (((along_A a).sq.times 18).add ((along_B a).times 6)).change fun _ => by ring
  exact straight_entry hs (speed₂ a h)
    ((((along_B a).sq.times 4).add ((along_E a).mul hr)).change (fun p => by ring))
    hr (along_rate a) p

lemma variation (h : reduced a) (p : Point) (hp : T a p ≠ 0) :
    first A (second a) p ≠ 0 := by
  intro hz
  have he := (straight a h p 0).1
  rw [hz,Pi.zero_apply,rate,field₀,rates,Matrix.cons_val_zero,mul_one] at he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (E_ne 2 p)) (mul_ne_zero (E_ne 3 p) hp) he.symm

lemma marked (h : reduced a) : ∃ p, T a p ≠ 0 := by
  by_contra! he
  have h₀ := he ![0,0,0]
  have h₁ := he ![0,0,1]
  norm_num [T,h.1,h.2.1] at h₀ h₁
  linarith

theorem reduced_rank (h : reduced a) {V : Set Point} (ho : IsOpen V) (hu : V.Nonempty) :
    pairRank V A (second a) = 2 := by
  obtain ⟨p,hp⟩ := marked a h
  exact rank_two (fun p => straight_wedge (v:=rates a p) (s:=rate a)
    (t:=adv (field a) (rate a)) (straight a h p))
    (present (fun q => anaFirst (anaA q) (anaB a q)) ⟨p,variation a h p hp⟩ ho hu)

end Third

end Power

end Heat.Helmholtz.Witness
