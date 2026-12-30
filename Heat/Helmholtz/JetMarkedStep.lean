module

public import Heat.Helmholtz.JetGap

@[expose] public section

/-! One further spatial order follows from either a simple common root or a double quadratic root. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

open Cylinder (Spec)
variable {p : Point} {s : Spec} {A B : Field s p} {n : ℕ} {ι : Type*}


variable {z w : GA p}

lemma Simple.value (ha : Simple A z) : (P s.η (coupling A A)).eval (read p z) = 0 := by
  have hx := congrArg (read p) ha.root
  rw [←eval_map_apply,map_pol,eval_mul,eval_ofNat,map_zero] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by norm_num)

lemma Simple.slope (ha : Simple A z) : (P s.η (coupling A A)).derivative.eval (read p z) ≠ 0 := by
  have hx := ha.ordinary
  rw [←eval_map_apply,←derivative_map,map_pol,derivative_mul,eval_add,eval_mul,eval_mul,
    eval_ofNat] at hx
  intro he
  apply hx
  rw [he,ha.value]
  ring

lemma Simple.step (ha : Simple A z) (hb : Simple B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    Matched (compare A B) (n+5) (n+7) := by
  have hm := compare_model A B
  refine ⟨?_,(h.fourth hm).2⟩
  obtain ⟨hu,hv⟩ := ha.powers hb he h
  have hp := (principal_kills h hm).1
  have hh := coupling_close (n := 1) (A := A) (B := B) (restrict h.1 (by omega))
  have hq := advance_close s.η hh (fun i => down (hh i))
  change Kills _ _ _ (restrictSymbol (extend coord) (advance s.η (coupling A B) (coupling A B))) at hp
  rw [symbol_close hq] at hp
  apply recover (h.harmonic hm (by omega)) h.1
  intro i hi
  rw [←form_X]
  have ht : 2*(n+5) = (2*n+9)+1 := by omega
  rw [ht] at hu hv hp hi
  exact simple_span (by omega) ha.value ha.slope (P_degree _ _) hu hv hp _ (by simpa using hi)

lemma Double.step (ha : Double A z) (hb : Double B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    Matched (compare A B) (n+5) (n+7) := by
  have hm := compare_model A B
  refine ⟨?_,(h.fourth hm).2⟩
  obtain ⟨hu,hv⟩ := ha.powers hb he h
  apply recover (h.harmonic hm (by omega)) h.1
  intro i hi
  rw [←form_X]
  exact double_span (by omega) hu hv _ (by simpa using hi)

end Heat.Helmholtz.ScalarJet
