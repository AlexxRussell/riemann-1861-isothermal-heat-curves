module

public import Heat.Flows.ShiftContact

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Shift
open Polynomial

variable {K : Type*} [Field K] {d : Derivation ℤ K K} {P Q S : K[X]} {f g : ℕ → K}

variable {D : Fin 3 → Derivation ℤ K K}

def caloric (D : Fin 3 → Derivation ℤ K K) (f : ℕ → K) : Prop :=
  diff (D 0) (diff (D 0) f) + diff (D 1) (diff (D 1) f) +
    diff (D 2) (diff (D 2) f) = step K f

lemma square (d : Derivation ℤ K K) (h : act P (diff d f) = 0) :
    act (P * P) (diff d (diff d f)) = 0 := by
  have hh := congrArg (act P) (differentiated d h)
  rw [add_right,commute P (coeffDiff d P),h,zero_right,zero_add,zero_right,←mul] at hh
  exact hh

lemma scalar (hc : caloric D f) (h : ∀ i, act P (diff (D i) f) = 0) :
    act (P * P) (step K f) = 0 := by
  rw [←hc,add_right,add_right,square _ (h 0),square _ (h 1),square _ (h 2),zero_add,zero_add]

theorem fourth [CharZero K] (hc : caloric D f) (h : ∀ i, act P (diff (D i) f) = 0)
    (i j : Fin 3) : act (X * coeffDiff (D i) P ^ 4) (diff (D j) f) = 0 := by
  have hh : act P (diff (D i) (step K f)) = 0 := by
    rw [diff_step,←X_apply,commute,h,zero_right]
  rw [mul,commute,X_apply,←diff_step]
  exact fourth_contact _ _ (scalar hc h) hh

def stationary (D : Fin 3 → Derivation ℤ K K) (P : K[X]) :=
  ∀ i, coeffDiff (D i) P = 0

def contact (D : Fin 3 → Derivation ℤ K K) (P : K[X]) :=
  ∀ i, P ∣ X * coeffDiff (D i) P ^ 4

lemma fixed_heat (hc : caloric D f) (hs : stationary D S) :
    caloric D (act S f) := by
  have hh (g : ℕ → K) (i : Fin 3) : diff (D i) (act S g) = act S (diff (D i) g) := by
    rw [leibniz,hs,zero_left,zero_add]
  unfold caloric
  rw [hh,hh,hh,hh,hh,hh,←add_right,←add_right,hc,←X_apply,←X_apply,commute]

end Shift
end Heat.Flows
