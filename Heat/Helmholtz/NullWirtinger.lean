module

public import Heat.Helmholtz.NullGeometry

@[expose] public section

/-! The two null-line equations force the conjugate Wirtinger derivative of the slope to vanish. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r P Q : Frac o}

lemma cancel_pair {s t u v : Frac o} (hn : s ≠ 0 ∨ t ≠ 0)
    (hr : s*u - t*v = 0) (hi : s*v + t*u = 0) : u = 0 ∧ v = 0 := by
  have hs := sum_sq_ne hn
  constructor
  · apply (mul_eq_zero.mp (show (s^2+t^2)*u = 0 by linear_combination s*hr+t*hi)).resolve_left hs
  apply (mul_eq_zero.mp (show (s^2+t^2)*v = 0 by linear_combination s*hi-t*hr)).resolve_left hs

lemma Ratio.reduced (h : Ratio a b P Q) (ht : Trace a b p q r) :
    p + 2*q*P + r*(P^2+Q^2) = 0 := by
  unfold Trace at ht
  rw [h.dx,h.dy] at ht
  have he : ((X a)^2+(Y a)^2)*(p + 2*q*P + r*(P^2+Q^2)) = 0 := by
    linear_combination ht
  exact (mul_eq_zero.mp he).resolve_left (sum_sq_ne h.nonzero)

lemma Ratio.root (h : Ratio a b P Q) (hp : Profile a b c m n p q r) (ht : Trace a b p q r) :
    X m = -P*X n + Q*Y n ∧ Y m = -P*Y n - Q*X n := by
  have h₀ : X m = p*X a + q*X b := hp.dm _
  have h₁ : Y m = p*Y a + q*Y b := hp.dm _
  have h₂ : X n = q*X a + r*X b := hp.dn _
  have h₃ : Y n = q*Y a + r*Y b := hp.dn _
  have he := h.reduced ht
  constructor <;> rw [h₂,h₃] <;> first
    | rw [h₀,h.dx,h.dy]; linear_combination X a * he
    | rw [h₁,h.dx,h.dy]; linear_combination Y a * he

lemma Ratio.slope_ne (h : Ratio a b P Q) (hp : Profile a b c m n p q r)
    (ht : Trace a b p q r) : X n ≠ 0 ∨ Y n ≠ 0 := by
  by_contra! hz
  obtain ⟨hm,hn⟩ := h.root hp ht
  simp only [hz.1,hz.2,mul_zero,add_zero,sub_zero] at hm hn
  have hu (v : Point) (hm : dir v m = 0) (hn : dir v n = 0) : dir v a = 0 := by
    rw [hp.dm] at hm
    rw [hp.dn] at hn
    have he : (p*r-q^2) * dir v a = 0 := by linear_combination r*hm-q*hn
    exact (mul_eq_zero.mp he).resolve_left hp.inv
  exact h.nonzero.elim (fun hv => hv (hu _ hm hz.1)) (fun hv => hv (hu _ hn hz.2))

lemma Ratio.conjugate (h : Ratio a b P Q) (hp : Profile a b c m n p q r)
    (ht : Trace a b p q r) (hr : NullRoot m n) : X P - Y Q = 0 ∧ X Q + Y P = 0 := by
  obtain ⟨h₁,h₂⟩ := h.root hp ht
  have hn := h.slope_ne hp ht
  obtain ⟨hr,hi⟩ := hr
  rw [h₁,h₂] at hr hi
  have he : E₂re m + P*E₂re n - Q*E₂im n = 0 ∧ E₂im m + Q*E₂re n + P*E₂im n = 0 := by
    apply cancel_pair hn
    · linear_combination -hr
    linear_combination -hi
  obtain ⟨he,hf⟩ := he
  simp only [E₂re,E₂im,h₁,h₂,X_mul,Y_mul,X_add,Y_add,X_sub,Y_sub,X_neg,Y_neg] at he hf
  apply cancel_pair hn
  · linear_combination -he
  linear_combination -hf

theorem Ratio.vertical (h : Ratio a b P Q) (hp : Profile a b c m n p q r)
    (ht : Trace a b p q r) (hr : NullRoot m n) (ha : Additional P Q) :
    Vertical P ∧ Vertical Q := by
  obtain ⟨he,hf⟩ := h.conjugate hp ht hr
  obtain ⟨hg,hh⟩ := ha
  exact ⟨⟨by linear_combination (he+hg)/2,by linear_combination (hf-hh)/2⟩,
    by linear_combination (hf+hh)/2,by linear_combination (hg-he)/2⟩

end Heat.Helmholtz.Null
