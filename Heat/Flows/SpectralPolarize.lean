module

public import Heat.Flows.SpectralBound
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}


def wronskian (x y : Vec) (f : Form) :=
  f x * f ((X : P) • y) - f y * f ((X : P) • x)

def mixed (x y : Vec) (l m : Form) :=
  l x * m ((X : P) • y) - l y * m ((X : P) • x) + m x * l ((X : P) • y) - m y * l ((X : P) • x)

lemma polarize (l m : Form) (hl : wronskian x y l = 0)
    (hm : wronskian x y m = 0) (hs : wronskian x y (l + m) = 0) :
    mixed x y l m = 0 := by
  simp only [wronskian,LinearMap.add_apply] at hl hm hs
  unfold mixed
  linear_combination hs - hl - hm

def RegularPair (N : Space) (x y : Vec) :=
  ∀ a b : ℝ, a • x + b • y ∈ N → a = 0 ∧ b = 0

def ScalarPair (N : Space) (x y : Vec) :=
  ∃ c : ℝ, (X : P) • x - c • x ∈ N ∧ (X : P) • y - c • y ∈ N

lemma eliminate {a b c d u v : ℝ} (h : a*d-b*c ≠ 0)
    (hl : a*v-b*u = 0) (hr : c*v-d*u = 0) : u = 0 ∧ v = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*u = 0 by linear_combination c*hl - a*hr)).resolve_left h
  apply (mul_eq_zero.mp (show (a*d-b*c)*v = 0 by linear_combination d*hl - b*hr)).resolve_left h

lemma eigen {l m : Form} {c : ℝ} (hx : l ((X : P) • x) = c * l x)
    (hy : l ((X : P) • y) = c * l y) (hm : mixed x y l m = 0) :
    l x * (m ((X : P) • y) - c * m y) - l y * (m ((X : P) • x) - c * m x) = 0 := by
  unfold mixed at hm
  rw [hx,hy] at hm
  linear_combination hm

namespace Frame
variable (s : Frame N)

theorem independent (h : RegularPair N x y) :
    ∃ l m : Form, s.Small l ∧ s.Small m ∧ l x ≠ 0 ∧ l x * m y - l y * m x ≠ 0 := by
  have hx : x ∉ N := fun hx => one_ne_zero ((h 1 0 (by simpa using hx)).1)
  obtain ⟨a,ha,l,hl,hn⟩ := s.separate hx
  have hv : (-l y) • x + l x • y ∉ N := fun he => hn (h _ _ he).2
  obtain ⟨b,hb,m,hm,he⟩ := s.separate hv
  refine ⟨l,m,⟨_,ha,hl⟩,⟨_,hb,hm⟩,hn,?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,neg_mul,add_comm,← sub_eq_add_neg] at he
  exact he

end Frame

end Spectral
end Heat.Flows
