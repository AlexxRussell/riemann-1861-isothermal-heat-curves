module

public import Heat.Flows.SpectralDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}


abbrev Form := Vec →ₗ[ℝ] ℝ

structure Killed (N : Space) (d : P) (l : Form) : Prop where
  rows : ∀ x ∈ N, l x = 0
  kill : ∀ x, l (d • x) = 0

lemma Killed.dvd {f : Form} (h : Killed N a f) (ha : a ∣ d) : Killed N d f := by
  obtain ⟨b,rfl⟩ := ha
  exact ⟨h.rows,fun x => by rw [mul_smul,h.kill]⟩

namespace Frame
variable (s : Frame N)

def Basic (d : P) := d = s.divisor ∨ (0 < s.free ∧ ∃ α : ℝ, d = X - C α)

lemma separate_one (i : Fin 4) (h : a ∣ s.a i) (hx : ¬a ∣ s.b.repr x i) :
    ∃ l : Form, Killed N a l ∧ l x ≠ 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℝ (AdjoinRoot.mk_eq_zero.not.mpr hx)
  let g := (AdjoinRoot.mkₐ a).toLinearMap.comp ((s.b.coord i).restrictScalars ℝ)
  let l := f.comp g
  have h₀ (z : Vec) (hz : a ∣ s.b.repr z i) : l z = 0 := by
    change f (AdjoinRoot.mk a (s.b.repr z i)) = 0
    rw [AdjoinRoot.mk_eq_zero.mpr hz,map_zero]
  refine ⟨l,⟨fun z hz => h₀ _ (h.trans (s.divides _ hz i)),fun z => h₀ _ ?_⟩,hf⟩
  rw [map_smul,smul_apply,smul_eq_mul]
  exact dvd_mul_right _ _

theorem separate (h : x ∉ N) :
    ∃ d : P, s.Basic d ∧ ∃ l : Form, Killed N d l ∧ l x ≠ 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp ((s.test x).not.mp h)
  by_cases hz : s.a i = 0
  · have he : ∃ α : ℝ, ¬ X - C α ∣ s.b.repr x i := by
      by_contra! hh
      apply hi
      have h₀ : s.b.repr x i = 0 :=
        Polynomial.funext fun r => by rw [eval_zero];exact dvd_iff_isRoot.mp (hh r)
      rw [h₀]
      exact dvd_zero _
    obtain ⟨r,hr⟩ := he
    have hf : 0 < s.free := Finset.card_pos.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
    exact ⟨_,Or.inr ⟨hf,r,rfl⟩,s.separate_one i (by rw [hz];exact dvd_zero _) hr⟩
  obtain ⟨l,hl,hn⟩ := s.separate_one i dvd_rfl hi
  exact ⟨_,Or.inl rfl,l,hl.dvd (s.factor i hz),hn⟩

end Frame

end Spectral
end Heat.Flows
