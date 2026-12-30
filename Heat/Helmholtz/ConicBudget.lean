module

public import Heat.Helmholtz.ConicMinor

@[expose] public section

/-! The quotient over the first three polynomial rows has representatives inside the jet degree budget. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {d k : ℕ} {R : ℕ → Row} {L : Dual} {W Z : Row}

def leading (R : ℕ → Row) := minor (R 0) (R 1) (R 2)

structure Table (R : ℕ → Row) : Prop where
  bound : ∀ k ≤ 6, Bounded (2*(k+1)) (R k)
  top : (leading R).natDegree = 12

lemma Bounded.add (hw : Bounded d W) (hz : Bounded d Z) : Bounded d (W+Z) :=
  fun i => (natDegree_add_le _ _).trans (max_le (hw i) (hz i))

lemma Bounded.sub (hw : Bounded d W) (hz : Bounded d Z) : Bounded d (W-Z) :=
  fun i => (natDegree_sub_le _ _).trans (max_le (hw i) (hz i))

lemma Table.basic (h : Table R) (hd : 3 ≤ d) (ht : Tests d R L)
    (P Q T : RingC) (hw : Bounded (2*d) (P • R 0 + Q • R 1 + T • R 2)) :
    L (P • R 0 + Q • R 1 + T • R 2) = 0 := by
  have h₀ : Bounded 2 (R 0) := h.bound 0 (by omega)
  have h₁ : Bounded 4 (R 1) := h.bound 1 (by omega)
  have h₂ : Bounded 6 (R 2) := h.bound 2 (by omega)
  have hz : (minor (R 0) (R 1) (R 2)).natDegree = 12 := h.top
  have hz' : (minor (R 1) (R 2) (R 0)).natDegree = 12 := by rw [← minor_cycle,hz]
  have hz'' : (minor (R 2) (R 0) (R 1)).natDegree = 12 := by rw [minor_cycle,hz]
  have hp := coefficient_budget h₀ h₁ h₂ hz (by omega) hw (by omega)
  have hw' : Bounded (2*d) (Q • R 1 + T • R 2 + P • R 0) := by
    rw [add_comm,← add_assoc]
    exact hw
  have hw'' : Bounded (2*d) (T • R 2 + P • R 0 + Q • R 1) := by
    rw [add_assoc,add_comm]
    exact hw
  have hq := coefficient_budget h₁ h₂ h₀ hz' (by omega) hw' (by omega)
  have ht' := coefficient_budget h₂ h₀ h₁ hz'' (by omega) hw'' (by omega)
  rw [map_add,map_add,ht _ (by omega) P hp,ht _ (by omega) Q hq,ht _ (by omega) T ht',add_zero,add_zero]

def Reduced (d : ℕ) (R : ℕ → Row) (L : Dual) (W : Row) : Prop :=
  ∃ Z, Bounded (2*d) Z ∧ L Z = 0 ∧ ∃ P Q T : RingC, W-Z = P • R 0 + Q • R 1 + T • R 2

lemma Reduced.vanish (h : Reduced d R L W) (hr : Table R) (hd : 3 ≤ d) (ht : Tests d R L)
    (hw : Bounded (2*d) W) : L W = 0 := by
  obtain ⟨Z,hz,he,P,Q,T,hP⟩ := h
  have hb := hw.sub hz
  rw [hP] at hb
  have ha := hr.basic hd ht P Q T hb
  rwa [← hP,map_sub,he,sub_zero] at ha

lemma Reduced.add (h : Reduced d R L W) (g : Reduced d R L Z) : Reduced d R L (W+Z) := by
  obtain ⟨U,hu,hv,P,Q,T,he⟩ := h
  obtain ⟨U',hu',hv',P',Q',T',he'⟩ := g
  refine ⟨U+U',hu.add hu',by rw [map_add,hv,hv',add_zero],P+P',Q+Q',T+T',?_⟩
  rw [add_sub_add_comm,he,he',add_smul,add_smul,add_smul]
  abel

end Heat.Helmholtz.Conic
