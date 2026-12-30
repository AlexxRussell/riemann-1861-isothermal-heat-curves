module

public import Heat.Flows.SpectralSeparate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}


namespace Frame
variable (s : Frame N)

def Small (l : Form) := ∃ d : P, s.Basic d ∧ Killed N d l

def Budget := s.torsion ≤ 6 ∧ (0 < s.free → s.torsion ≤ 5)

lemma forced (h : ∀ l, s.Small l → l x = 0) : x ∈ N := by
  by_contra hn
  obtain ⟨d,hd,l,hl,hx⟩ := s.separate hn
  exact hx (h l ⟨_,hd,hl⟩)

variable {s}

lemma Basic.ne (h : s.Basic d) : d ≠ 0 := by
  rcases h with rfl|⟨_,r,rfl⟩
  · exact s.nonzero
  exact X_sub_C_ne_zero _

lemma Basic.bound (h : s.Basic d) (hb : s.Budget) : d.natDegree ≤ 6 := by
  rcases h with rfl|⟨_,r,rfl⟩
  · rw [s.degree]
    exact hb.1
  rw [natDegree_X_sub_C]
  decide

lemma Basic.joint {e : P} (h : s.Basic d) (k : s.Basic e) (hb : s.Budget) :
    ∃ p : P, p ≠ 0 ∧ p.natDegree ≤ 6 ∧ d ∣ p ∧ e ∣ p := by
  by_cases hd : d = e
  · exact ⟨d,h.ne,h.bound hb,dvd_rfl,hd.symm.dvd⟩
  refine ⟨d*e,mul_ne_zero h.ne k.ne,?_,dvd_mul_right _ _,dvd_mul_left _ _⟩
  rw [natDegree_mul h.ne k.ne]
  rcases h with rfl|⟨hf,r,rfl⟩ <;> rcases k with rfl|⟨hg,t,rfl⟩
  · exact (hd rfl).elim
  · rw [natDegree_X_sub_C,s.degree]
    exact Nat.succ_le_succ (hb.2 hg)
  · rw [natDegree_X_sub_C,s.degree,add_comm]
    exact Nat.succ_le_succ (hb.2 hf)
  rw [natDegree_X_sub_C,natDegree_X_sub_C]
  decide

lemma Small.sum {l m : Form} (h : s.Small l) (k : s.Small m) (hb : s.Budget) :
    ∃ d : P, d ≠ 0 ∧ d.natDegree ≤ 6 ∧ Killed N d (l + m) := by
  obtain ⟨a,ha,hl⟩ := h
  obtain ⟨b,hb',hm⟩ := k
  obtain ⟨p,hp,hd,hu,hv⟩ := ha.joint hb' hb
  exact ⟨p,hp,hd,fun _ hx => by rw [LinearMap.add_apply,hl.rows _ hx,hm.rows _ hx,zero_add],
    fun _ => by rw [LinearMap.add_apply,(hl.dvd hu).kill,(hm.dvd hv).kill,zero_add]⟩

end Frame

end Spectral
end Heat.Flows
