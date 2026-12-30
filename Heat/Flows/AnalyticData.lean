module

public import Heat.Flows.AnalyticRecurrence

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace SpatialField
open Thermal FiniteHeat Polynomial
open scoped Topology

variable {U : Region} {f g : Scalar} {x : Point}

variable {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}

lemma lift_rows {F : ℕ → Scalar} (h : ∀ n, AnalyticOnNhd ℝ (F n) U.space)
    (he : ∀ n, EqOn (traceLap (F n)) (F (n+1)) U.space) :
    caloricRows U (fun n => restrict U (h n)) := by
  intro n
  have hh (i) : partialD U i (partialD U i (restrict U (h n))) =
      restrict U (f := dir i (dir i (F n))) (fun _ hx => ana_dir (ana_dir (h n _ hx) i) i) := by
    rw [partialD_restrict]
    exact partialD_restrict (f := dir i (F n)) (fun _ hx => ana_dir (h n _ hx) i) i
  rw [hh 0,hh 1,hh 2]
  apply Subtype.ext
  funext x
  exact he n x.property

lemma lift_gradient {F : ℕ → Scalar} (h : ∀ n, AnalyticOnNhd ℝ (F n) U.space)
    (he : ∀ n, EqOn (traceLap (F n)) (F (n+1)) U.space) (i : Fin 3) :
    caloricRows U (partialD U i ∘ fun n => restrict U (h n)) := by
  simp only [Function.comp_def,partialD_restrict]
  apply lift_rows
  intro n x hx
  rw [←dir_trace (h n x hx) i]
  have hh := (he n).eventuallyEq_of_mem (U.dom.mem_nhds hx)
  rw [dir,hh.fderiv_eq]
  rfl

abbrev sample (U : Region) (E : Point → Point → Prop) (I : Set ℝ) :=
  {u // solves U.space E I u} × ↥I

def entry (a : sample U E I) (n : ℕ) := (timeLap^[n] a.1.val) a.2

lemma entry_analytic (hi : IsOpen I) (a : sample U E I) (n : ℕ) :
    AnalyticOnNhd ℝ (entry a n) U.space :=
  (Fixed.iterated U.dom hi a.1.property n).1.spatial_analytic U.dom hi _ a.2.property

lemma entry_heat (hi : IsOpen I) (a : sample U E I) (n : ℕ) :
    EqOn (traceLap (entry a n)) (entry a (n+1)) U.space := by
  intro x hx
  rw [trace_lap (entry_analytic hi a n _ hx),entry,entry,Function.iterate_succ_apply']
  rfl

def data (hi : IsOpen I) (a : sample U E I) (n : ℕ) : RingOf U :=
  restrict U (entry_analytic hi a n)

lemma data_apply (hi : IsOpen I) (a : sample U E I) (n : ℕ) (i : Fin 3) (x : U.space) :
    (partialD U i (data hi a n)).val x = gradient (entry a n) x i := by
  rw [data,partialD_restrict]
  exact direction_coord (entry_analytic hi a n _ x.property) i


lemma applied_formula {P : ℝ[X]} (h : P.natDegree ≤ 3) (u : ℝ → Scalar)
    (p : Point) (t : ℝ) (i : Fin 3) :
    Fixed.applied P u p t i =
      ∑ j : Fin 4, P.coeff j.val * gradient ((timeLap^[j.val] u) t) p i := by
  rw [Fixed.applied,Finset.sum_apply,Fin.sum_univ_eq_sum_range
    (fun j => P.coeff j * gradient ((timeLap^[j] u) t) p i)]
  simp only [Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hn
  simp only [Finset.mem_range] at hj hn
  rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < j),zero_mul]

lemma shift_entry (a : sample U E I) (n j : ℕ) :
    entry a (n+j) = (timeLap^[j] (timeLap^[n] a.1.val)) a.2 := by
  rw [entry,add_comm n,Function.iterate_add_apply]

lemma kernel_data (hi : IsOpen I) (P : U.space → ℝ[X])
    (hp : ∀ x, (P x).natDegree ≤ 3)
    (he : ∀ x : U.space, Fixed.annihilates U.space E I x (P x)) :
    rows (data (U := U) (E := E) hi) ⊆ kernelRows U (n := 4) (fun x i => (P x).coeff i.val) := by
  rintro v ⟨a,i,n,hv⟩ x
  have hsol := Fixed.iterated U.dom hi a.1.property n
  have hh := congrFun (he x _ hsol _ a.2.property) i
  rw [applied_formula (hp x)] at hh
  change ∑ j, (v j).val x * (P x).coeff j.val = 0
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro j _
  rw [hv j,data_apply,shift_entry,mul_comm]

end SpatialField
end Heat.Flows
