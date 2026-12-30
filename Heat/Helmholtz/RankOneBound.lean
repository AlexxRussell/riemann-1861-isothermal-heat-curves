module

public import Heat.Helmholtz.RankOneUnique
public import Heat.Helmholtz.PencilRank

@[expose] public section

/-! The gradient of a solution determines a rank-one profile up to
an additive constant. Either characteristic equation gives an explicit
linear rule for its second derivative on the corresponding patch. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {p : Labels} {s : Data p} {f g : germs p} {μ ν ρ : ℝ}

def Usable (s : Data p) : Prop :=
  IsUnit s.coeff ∨ (s.coeff = 0 ∧ IsUnit s.slope)

lemma cancel_ideal {I : Ideal (germs p)} {a b : germs p} (ha : IsUnit a)
    (he : a*b ∈ I) : b ∈ I := by
  obtain ⟨u,rfl⟩ := ha
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using I.mul_mem_left (↑u⁻¹) he

namespace Solution

lemma second_mem (hf : Solution s μ ν ρ f) (hd : μ ≠ ν) (hs : Usable s)
    {I : Ideal (germs p)} (hx : X f ∈ I) (hy : Y f ∈ I) : X (X f) ∈ I := by
  rcases hs with h|⟨hz,hu⟩
  · apply cancel_ideal h
    rw [hf.characteristic]
    exact I.add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ hx)
  have h := hf.characteristic_x
  rw [hz,show X (0 : germs p) = 0 from diff_zero _,zero_mul,zero_mul,zero_add] at h
  have hr : IsUnit (scalar p (μ-ν)) := Order.unit_of_ne (sub_ne_zero.mpr hd)
  apply cancel_ideal (hr.mul hu)
  rw [eq_neg_of_add_eq_zero_left h.symm]
  exact I.neg_mem (I.mul_mem_left _ hx)

theorem constant (hf : Solution s μ ν ρ f) (hd : μ ≠ ν) (hs : Usable s)
    (hx : Order.evaluate p (X f) = 0) (hy : Order.evaluate p (Y f) = 0) :
    ∃ k : ℝ, ρ*k = 0 ∧ f = scalar p k := by
  have hj (n : ℕ) : X f ∈ Order.vanish p n ∧ Y f ∈ Order.vanish p n := by
    induction n with
    | zero => exact ⟨hx,hy⟩
    | succ n ih =>
      have hxx := hf.second_mem hd hs ih.1 ih.2
      have hxy : X (Y f) ∈ Order.vanish p n := by
        rw [hf.xy]
        exact (Order.vanish p n).mul_mem_left _ hxx
      have hyy : Y (Y f) ∈ Order.vanish p n := by
        rw [hf.yy]
        exact (Order.vanish p n).mul_mem_left _ hxy
      exact ⟨Order.succ_jet.mpr ⟨ih.1,hxx,by rw [yx]; exact hxy⟩,
        Order.succ_jet.mpr ⟨ih.2,hxy,hyy⟩⟩
  obtain ⟨k,hk⟩ := Bivariate.constant f (Order.separated _ fun n => (hj n).1)
    (Order.separated _ fun n => (hj n).2)
  refine ⟨k,?_,hk⟩
  have h := congrArg (Order.evaluate p) hf.mode
  rw [hk] at h
  simpa [X,Y] using h.symm

lemma add (hf : Solution s μ ν ρ f) (hg : Solution s μ ν ρ g) :
    Solution s μ ν ρ (f+g) := by
  constructor
  · simp only [X,Y,diff_add]
    linear_combination hf.xy + hg.xy
  · simp only [X,Y,diff_add]
    linear_combination hf.yy + hg.yy
  simp only [X,Y,diff_add]
  linear_combination hf.mode + hg.mode

lemma scale (hf : Solution s μ ν ρ f) (r : ℝ) : Solution s μ ν ρ (scalar p r*f) := by
  constructor
  · simp only [X,Y,diff_mul,diff_scalar,zero_mul,zero_add]
    linear_combination scalar p r * hf.xy
  · simp only [X,Y,diff_mul,diff_scalar,zero_mul,zero_add]
    linear_combination scalar p r * hf.yy
  simp only [X,Y,diff_mul,diff_scalar,zero_mul,zero_add]
  linear_combination scalar p r * hf.mode

end Solution

def gradientData (f : germs p) : Labels :=
  ![Order.evaluate p (X f),Order.evaluate p (Y f)]

lemma combination (f : Fin 3 → germs p) (r : Fin 3 → ℝ)
    (hf : ∀ i, Solution s μ ν ρ (f i)) (t : Finset (Fin 3)) :
    Solution s μ ν ρ (∑ i ∈ t, scalar p (r i)*f i) ∧
    gradientData (∑ i ∈ t, scalar p (r i)*f i) = ∑ i ∈ t, r i • gradientData (f i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    refine ⟨⟨by simp [X,Y],by simp [Y,X],by simp [X,Y]⟩,?_⟩
    funext i
    fin_cases i <;> simp [gradientData,X,Y]
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih.2]
    refine ⟨((hf i).scale (r i)).add ih.1,?_⟩
    funext j
    fin_cases j <;> simp [gradientData,X,Y]

theorem dependent (f : Fin 3 → germs p) (hd : μ ≠ ν) (hs : Usable s)
    (hf : ∀ i, Solution s μ ν ρ (f i)) :
    ∃ r : Fin 3 → ℝ, (∃ i, r i ≠ 0) ∧ ∃ k : ℝ, ρ*k = 0 ∧
      (∑ i, scalar p (r i)*f i) = scalar p k := by
  have hn : ¬ LinearIndependent ℝ (fun i => gradientData (f i)) := by
    intro hh
    have he := hh.fintype_card_le_finrank
    simp [Labels] at he
  obtain ⟨r,hr,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨hf',he⟩ := combination f r hf Finset.univ
  have hz := he.trans hr
  exact ⟨r,hi,hf'.constant hd hs (congrFun hz 0) (congrFun hz 1)⟩

end Singular

end Heat.Helmholtz.Fiber
