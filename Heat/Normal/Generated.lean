module

public import Heat.Normal.Direction

@[expose] public section

/-! Homogeneous binary expressions in two fixed forms, with both basis change
and replacement by two other forms after clearing a common denominator. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

def Generated (A B : Poly) : ℕ → Poly → Prop
  | 0, p => ∃ c : ℝ, p = C c
  | n+1, p => ∃ f g, Generated A B n f ∧ Generated A B n g ∧ p = A*f + B*g

namespace Generated
variable {A B f g : Poly} {m n : ℕ}

lemma zero (A B : Poly) (n : ℕ) : Generated A B n 0 := by
  induction n with
  | zero => exact ⟨0,(map_zero C).symm⟩
  | succ n ih => exact ⟨0,0,ih,ih,by simp⟩

lemma const (A B : Poly) (a : ℝ) : Generated A B 0 (C a) := ⟨a,rfl⟩

lemma one (A B : Poly) : Generated A B 0 1 := ⟨1,(map_one C).symm⟩

lemma first (A B : Poly) : Generated A B 1 A :=
  ⟨1,0,one _ _,zero _ _ _,by simp⟩

lemma second (A B : Poly) : Generated A B 1 B :=
  ⟨0,1,zero _ _ _,one _ _,by simp⟩

lemma add (hf : Generated A B m f) (hg : Generated A B m g) : Generated A B m (f+g) := by
  induction m generalizing f g with
  | zero =>
    obtain ⟨a,rfl⟩ := hf
    obtain ⟨b,rfl⟩ := hg
    exact ⟨a+b,(map_add C a b).symm⟩
  | succ m ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    obtain ⟨r,s,hr,hs,rfl⟩ := hg
    exact ⟨p+r,q+s,ih hp hr,ih hq hs,by ring⟩

lemma scale (hf : Generated A B m f) (a : ℝ) : Generated A B m (C a*f) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨b,rfl⟩ := hf
    exact ⟨a*b,(map_mul C a b).symm⟩
  | succ m ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    exact ⟨_,_,ih hp,ih hq,by ring⟩

lemma mul (hf : Generated A B m f) (hg : Generated A B n g) : Generated A B (m+n) (f*g) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := hf
    rw [Nat.zero_add]
    exact hg.scale a
  | succ m ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    rw [Nat.succ_add]
    exact ⟨_,_,ih hp,ih hq,by ring⟩

lemma pow (hf : Generated A B 1 f) (n : ℕ) : Generated A B n (f^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _ _
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma sum {ι : Type} (s : Finset ι) (p : ι → Poly)
    (h : ∀ i ∈ s, Generated A B m (p i)) : Generated A B m (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma binary (hf : Generated A B 1 f) (hg : Generated A B 1 g)
    (p : Polynomial ℝ) (m : ℕ) : Generated A B m (binaryEval p m f g) := by
  apply sum
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e := ((hf.pow i).mul (hg.pow (m-i))).scale (p.coeff i)
  rwa [Nat.add_sub_of_le h] at e

lemma rescale (hf : Generated A B m f) (D : Poly) :
    Generated (D*A) (D*B) m (D^m*f) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := hf
    exact ⟨a,by simp⟩
  | succ m ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    exact ⟨_,_,ih hp,ih hq,by rw [pow_succ]; ring⟩

lemma fixed {u : Ix → ℝ} (hf : Generated A B m f) (ha : Fixed u A) (hb : Fixed u B) :
    Fixed u f := by
  induction m generalizing f with
  | zero =>
    obtain ⟨a,rfl⟩ := hf
    exact Fixed.const _ _
  | succ m ih =>
    obtain ⟨p,q,hp,hq,rfl⟩ := hf
    exact (ha.mul (ih hp)).add (hb.mul (ih hq))

lemma linear (h : Generated A B 1 f) : ∃ a b : ℝ, f = C a*A + C b*B := by
  obtain ⟨_,_,⟨a,rfl⟩,⟨b,rfl⟩,rfl⟩ := h
  exact ⟨a,b,by ring⟩

lemma quadratic (h : Generated A B 2 f) : ∃ a b c : ℝ, f = C a*A^2 + C b*(A*B) + C c*B^2 := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  obtain ⟨a,b,rfl⟩ := linear hp
  obtain ⟨c,d,rfl⟩ := linear hq
  exact ⟨a,b+c,d,by rw [map_add]; ring⟩

lemma cubic (h : Generated A B 3 f) : ∃ a b c d : ℝ,
    f = C a*A^3 + C b*(A^2*B) + C c*(A*B^2) + C d*B^3 := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  obtain ⟨a,b,c,rfl⟩ := quadratic hp
  obtain ⟨d,e,g,rfl⟩ := quadratic hq
  exact ⟨a,b+d,c+e,g,by rw [map_add,map_add]; ring⟩

end Generated
end Heat.Normal
