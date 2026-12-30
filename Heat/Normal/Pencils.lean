module

public import Heat.Normal.Coordinates

@[expose] public section

/-!
# Quadratic pencils in the six normal forms

Sums of projected cubes, nontrivial Jordan eigenspaces and the two null
directions of a diagonal pencil all reduce to two-gradient identities.
The cancellation argument for the null directions also works over ℂ.
-/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {K : Type} [CommRing K]

def Chain (x y f : P K) : Prop :=
  Two x y f ∧ Two x y (L f) ∧ Two x y (L (L f))

namespace Chain

variable {x y f g : P K}

theorem sound (h : Chain x y f) : Admissible f := h.1.stays h.2.1 h.2.2

theorem scale (h : Chain x y f) (a : K) : Chain x y (C a * f) := by
  unfold Chain
  rw [L_scale, L_scale]
  exact ⟨h.1.scale a, h.2.1.scale a, h.2.2.scale a⟩

theorem add (h : Chain x y f) (k : Chain x y g) : Chain x y (f+g) := by
  unfold Chain
  rw [L_add, L_add]
  exact ⟨h.1.add k.1, h.2.1.add k.2.1, h.2.2.add k.2.2⟩

theorem swap (h : Chain x y f) : Chain y x f := by
  have flip (p : P K) (hp : Two x y p) : Two y x p := by
    obtain ⟨a,b,ha⟩ := hp
    exact ⟨b, a, fun i => (ha i).trans (add_comm _ _)⟩
  exact ⟨flip _ h.1, flip _ h.2.1, flip _ h.2.2⟩

end Chain

lemma square_trace (M N : Mat K) (a b : K) (hM : Sym M)
    (h : M*M = a • M + b • N) :
    L (Q M ^ 2) = C (4*tr M+8*a) * Q M + C (8*b) * Q N := by
  rw [L_sq, LQ M hM, GQ M M hM hM, h, Q_add, Q_scale, Q_scale]
  simp only [map_add, map_mul, map_ofNat]
  ring

lemma cube_trace (M N : Mat K) (a b : K) (hM : Sym M)
    (h : M*M = a • M + b • N) :
    L (Q M ^ 3) = C (6*tr M+24*a) * Q M^2 + C (24*b) * (Q M * Q N) := by
  rw [L_cube, LQ M hM, GQ M M hM hM, h, Q_add, Q_scale, Q_scale]
  simp only [map_add, map_mul, map_ofNat]
  ring

/-- Cancellation for the two null lines, before descending from ℂ. -/
theorem null_cubes (M N : Mat K) (a b c d u w : K) (hM : Sym M) (hN : Sym N)
    (hm : M*M = a • M + b • N) (hn : N*N = c • M + d • N)
    (hw : u*b + w*c = 0) :
    Chain (Q M) (Q N) (C u * Q M^3 + C w * Q N^3) := by
  have hn' := hn.trans (add_comm _ _)
  have hx := Two.left (Q M) (Q N)
  have hy := Two.right (Q M) (Q N)
  have e : L (C u * Q M^3 + C w * Q N^3) =
      C (u*(6*tr M+24*a)) * Q M^2 + C (w*(6*tr N+24*d)) * Q N^2 := by
    rw [L_add, L_scale, L_scale, cube_trace M N a b hM hm, cube_trace N M d c hN hn']
    have he := congrArg (C : K →+* P K) hw
    simp only [map_add, map_mul, map_ofNat, map_zero] at he ⊢
    linear_combination 24 * Q M * Q N * he
  unfold Chain
  rw [e, L_add, L_scale, L_scale, square_trace M N a b hM hm, square_trace N M d c hN hn']
  exact ⟨((hx.pow 3).scale _).add ((hy.pow 3).scale _),
    ((hx.pow 2).scale _).add ((hy.pow 2).scale _),
    (((hx.scale _).add (hy.scale _)).scale _).add (((hy.scale _).add (hx.scale _)).scale _)⟩

theorem projection_pair (M N : Mat K) (a b : K) (hM : Proj M) (hN : Proj N) :
    Admissible (C a * Q M^3 + C b * Q N^3) :=
  (null_cubes M N 1 0 0 1 a b hM.1 hN.1 (by simp [hM.2]) (by simp [hN.2])
    (by simp)).sound

lemma square_projection (M : Mat K) (h : Proj M) :
    L (Q M^2) = C (4*tr M+8) * Q M := by
  simpa using square_trace M M 1 0 h.1 (by simp [h.2])

lemma cube_projection (M : Mat K) (h : Proj M) :
    L (Q M^3) = C (6*tr M+24) * Q M^2 := by
  simpa using cube_trace M M 1 0 h.1 (by simp [h.2])

theorem projection_chain (M : Mat K) (hM : Proj M) (y : P K) :
    Chain (Q M) y (Q M^3) := by
  have hx := Two.left (Q M) y
  unfold Chain
  rw [cube_projection M hM, L_scale, square_projection M hM]
  exact ⟨hx.pow 3, (hx.pow 2).scale _, (hx.scale _).scale _⟩

theorem harmonic_projection (M : Mat K) (hM : Proj M) (a : K) (p : P K)
    (hp : L p = 0) : Admissible (p + C a * Q M^3) := by
  have hp' : Chain (Q M) p p := by
    unfold Chain
    rw [hp, L_zero]
    exact ⟨Two.right _ _, Two.zero _ _, Two.zero _ _⟩
  exact (hp'.add ((projection_chain M hM p).scale a)).sound

lemma jordan_dot (M N : Mat K) (d : K) (hM : Sym M) (hN : Sym N)
    (h : M*N + N*M = (2*d) • N) :
    2 * G (Q M) (Q N) = C (8*d) * Q N := by
  rw [two_mul]
  conv_lhs => rhs; rw [G_comm]
  rw [GQ M N hM hN, GQ N M hN hM, ← mul_add, ← Q_add, h, Q_scale]
  simp only [map_mul, map_ofNat]
  ring

lemma jordan_product (M N : Mat K) (d : K) (hM : Sym M) (hN : Sym N)
    (h : M*N + N*M = (2*d) • N) :
    L (Q M * Q N) = C (2*tr N) * Q M + C (2*tr M+8*d) * Q N := by
  rw [L_mul, jordan_dot M N d hM hN h, LQ M hM, LQ N hN]
  simp only [map_add]
  ring

lemma jordan_cubic (M N : Mat K) (d : K) (hM : Proj M) (hN : Sym N)
    (h : M*N + N*M = (2*d) • N) :
    L (Q M^2 * Q N) = C (2*tr N) * Q M^2 + C (4*tr M+8+16*d) * (Q M * Q N) := by
  rw [L_mul, square_projection M hM, G_sq, LQ N hN]
  have he := jordan_dot M N d hM.1 hN h
  simp only [map_mul, map_add, map_ofNat] at he ⊢
  linear_combination 2 * Q M * he

theorem jordan_chain (M N : Mat K) (d : K) (hM : Proj M) (hN : Sym N)
    (h : M*N + N*M = (2*d) • N) : Chain (Q M) (Q N) (Q M^2 * Q N) := by
  have hx := Two.left (Q M) (Q N)
  have hy := Two.right (Q M) (Q N)
  unfold Chain
  rw [jordan_cubic M N d hM hN h, L_add, L_scale, L_scale, square_projection M hM,
    jordan_product M N d hM.1 hN h]
  exact ⟨(hx.pow 2).mul hy, ((hx.pow 2).scale _).add ((hx.mul hy).scale _),
    ((hx.scale _).scale _).add (((hx.scale _).add (hy.scale _)).scale _)⟩

theorem jordan_family (M N : Mat K) (a d : K) (hM : Proj M) (hN : Sym N)
    (h : M*N + N*M = (2*d) • N) :
    Admissible (Q M^2 * (C a * Q M + Q N)) := by
  rw [show Q M^2 * (C a * Q M + Q N) = C a * Q M^3 + Q M^2 * Q N by ring]
  exact (((projection_chain M hM (Q N)).scale a).add (jordan_chain M N d hM hN h)).sound

theorem axial_family (M N : Mat K) (a b c d : K) (hM : Proj M) (hN : Proj N)
    (h : M*N + N*M = 0) :
    Admissible (C a * Q M^3 + C b * (Q M^2 * Q N) +
      C c * (Q N^2 * Q M) + C d * Q N^3) := by
  have h₁ := projection_chain M hM (Q N)
  have h₂ := jordan_chain M N 0 hM hN.1 (by simp [h])
  have h₃ := (jordan_chain N M 0 hN hM.1 (by rw [add_comm, h]; simp)).swap
  have h₄ := (projection_chain N hN (Q M)).swap
  exact ((((h₁.scale a).add (h₂.scale b)).add (h₃.scale c)).add (h₄.scale d)).sound

end Heat.Normal
