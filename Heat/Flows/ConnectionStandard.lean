module

public import Heat.Flows.ConnectionPrincipal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection

open Reduced
variable {M N : Law}


open Matrix

lemma Regular.free (h : Regular M N p) (x y : RealRow) :
    (fstTable M N p x * fstTable M N p x) 0 3 ≠ 0 ∨
    (fstTable M N p x * sndTable M N p y) 0 3 ≠ 0 := by
  have he : fstTable M N p x 0 = axis 1 := rfl
  rw [mul_apply_eq_vecMul,mul_apply_eq_vecMul,he,axis_mul,axis_mul]
  change (frozen M N p).xx 3 ≠ 0 ∨ (frozen M N p).xy 3 ≠ 0
  rw [Pair.last_xx,Pair.last_xy,neg_ne_zero]
  by_contra! hh
  have hb := (frozen M N p).bezout h.frozen_good
  simp [hh.1,hh.2] at hb

lemma Regular.trace (h : Regular M N p) (x : RealRow) :
    ∃ a b : ℝ, a • fstTable M N p x 1 + b • fstTable M N p x 2 = axis 0 := by
  refine ⟨N.a p,N.b p,?_⟩
  have he := (frozen M N p).spectral h.frozen_good
  simp only [frozen,zero_smul,add_zero,one_smul] at he
  exact he

theorem Regular.standard (h : Regular M N p) : Standard (Connection.hor M N) (Connection.ver M N) p := by
  obtain ⟨x,hx⟩ := h.hor
  obtain ⟨y,hy⟩ := h.ver
  exact ⟨_,_,⟨_,_,h.represents.horizontal,h.represents.vertical⟩,hx,hy,
    h.represents.exactRows h.good,h.free x y,rfl,rfl,h.trace x⟩

open Frobenius

lemma Regular.rectangle (h : Connection.Regular M N p) :
    ∃ J K, p ∈ box J K ∧ OnBox (Connection.hor M N) (Connection.ver M N) J K :=
  Frobenius.rectangle (h.near.mono fun _ hh => hh.standard)


end Connection
end Field
end Spectral
end Heat.Flows
