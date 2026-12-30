module

public import Heat.Helmholtz.RecoveryKoszul

@[expose] public section

/-! Separate a quadratic in the Gram parameter by two vertical derivatives, using only its nonzero first derivative. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

variable {F G K L : Rows p}


def Fixed (I : Ideal (germs p)) (V : Vec p) (c : germs p) := walk V c ∈ I

lemma Fixed.add (h : Fixed I V c) (k : Fixed I V d) : Fixed I V (c+d) := by
  rw [Fixed,walk_add]
  exact I.add_mem h k

lemma Fixed.mul (h : Fixed I V c) (k : Fixed I V d) : Fixed I V (c*d) := by
  rw [Fixed,walk_mul]
  exact I.add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ k)

lemma fixed_const (I : Ideal (germs p)) (V : Vec p) (r : ℝ) : Fixed I V (const p r) := by
  rw [Fixed,walk_const]
  exact I.zero_mem

lemma fixed_two (I : Ideal (germs p)) (V : Vec p) : Fixed I V 2 := by
  simpa only [map_ofNat] using fixed_const I V 2

lemma halve (h : 2*f ∈ I) : f ∈ I := by
  apply cancel (x := (2:germs p)) _ h
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2:ℝ) ≠ 0)).map (const p)

lemma separate_first (hs : Stable I V) (hr : IsUnit (walk V t)) (hf : Fixed I V f)
    (hg : Fixed I V g) (he : f+t*g ∈ I) : f ∈ I ∧ g ∈ I := by
  have h := hs _ he
  rw [walk_add,walk_mul] at h
  have hk := I.sub_mem (I.sub_mem h hf) (I.mul_mem_left t hg)
  have hh : g ∈ I := cancel hr (by simpa only [add_sub_cancel_left,add_sub_cancel_right] using hk)
  exact ⟨by simpa only [add_sub_cancel_right] using I.sub_mem he (I.mul_mem_left t hh),hh⟩

lemma separate (hs : Stable I V) (hr : IsUnit (walk V t)) (hf : Fixed I V f)
    (hg : Fixed I V g) (hh : Fixed I V h) (he : f+t*g + (t*t)*h ∈ I) :
    f ∈ I ∧ g ∈ I ∧ h ∈ I := by
  have hd : g+t*(2*h) ∈ I := by
    apply cancel hr
    have hk := I.sub_mem (hs _ he) (I.add_mem (I.add_mem hf (I.mul_mem_left t hg))
      (I.mul_mem_left (t*t) hh))
    simp only [walk_add,walk_mul] at hk
    convert hk using 1
    ring
  obtain ⟨hu,hv⟩ := separate_first hs hr hg ((fixed_two I V).mul hh) hd
  have hz := halve hv
  have hm := I.sub_mem he (I.mul_mem_left (t*t) hz)
  rw [add_sub_cancel_right] at hm
  exact ⟨(separate_first hs hr hf hg hm).1,hu,hz⟩

def Basic (I : Ideal (germs p)) (V : Vec p) (F : Rows p) :=
  ∀ i j, Fixed I V (F i j)

lemma Tracks.basic (h : Tracks a b F) (ha : Fixed I V a) (hb : Fixed I V b) :
    Basic I V F := by
  intro i j
  rw [Fixed,h.walk]
  exact I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)

lemma Basic.sub (h : Basic I V F) (k : Basic I V G) : Basic I V (F-G) := by
  intro i j
  rw [Fixed,Pi.sub_apply,Pi.sub_apply,walk_sub]
  exact I.sub_mem (h i j) (k i j)

lemma Basic.contracts (h : Basic I V F) (hc : Fixed I V c) (hd : Fixed I V d)
    (ht : Fixed I V t) : Basic I V (contract c d t F) := by
  intro i j
  rw [contract_at]
  exact ((hc.mul (h _ _)).add (((fixed_two I V).mul hd).mul (h _ _))).add (ht.mul (h _ _))

end Heat.Helmholtz.Recovery
