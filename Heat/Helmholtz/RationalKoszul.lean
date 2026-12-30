module

public import Heat.Helmholtz.RationalCubic

@[expose] public section

/-! The symmetric pencil system closes at degree five via the cubic inverse and commutation of the two symbols. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

variable {F G : ℕ → ℕ → Batch p}

lemma contract_comm (c d t u v b : Batch p) (F : ℕ → ℕ → Batch p) :
    contract c d t (contract u v b F) = contract u v b (contract c d t F) := by
  funext i j
  simp only [contract_at]
  ring

lemma contract_add (c d t : Batch p) (F G : ℕ → ℕ → Batch p) :
    contract c d t (F+G) = contract c d t F + contract c d t G := by
  funext i j
  simp only [contract_at,Pi.add_apply]
  ring

lemma Prefix.contracts (h : Prefix s (n+2) F) (ha : Known (readAt p) s a)
    (hb : Known (readAt p) s b) (hc : Known (readAt p) s c) :
    Prefix s n (contract a b c F) := by
  intro i j hij
  exact ((ha.mul (h (i+2) j (by omega))).add
    ((Known.two.mul hb).mul (h (i+1) (j+1) (by omega)))).add (hc.mul (h i (j+2) (by omega)))

lemma Prefix.right (h : Prefix s n (F+G)) (hf : Prefix s n F) : Prefix s n G := by
  intro i j hij
  simpa only [Pi.add_apply,add_sub_cancel_left] using (h i j hij).sub (hf i j hij)

lemma Prefix.left (h : Prefix s n (F+G)) (hg : Prefix s n G) : Prefix s n F := by
  rw [add_comm] at h
  exact h.right hg

theorem Visible.koszul (h : Visible s 4 X) (hv : Tangent s (Rational.normal X))
    (hf : Chart X.a X.b F) (hg : Chart X.a X.b G)
    (hF : Prefix s 4 F) (hG : Prefix s 4 G) (he : Prefix s 3 (quad X F G)) :
    Prefix s 5 F ∧ Prefix s 5 G := by
  obtain ⟨hc,hm,hd⟩ := separate_quad h hv hf hg he
  have hC := h.C 0 0 (by decide)
  have hD := h.D 0 0 (by decide)
  have hU := h.U 0 0 (by decide)
  have hV := h.V 0 0 (by decide)
  have h₁ := hc.contracts hU hV Known.one
  have h₂ := hm.contracts hU hV Known.one
  rw [contract_comm] at h₁
  rw [contract_add,contract_comm (X.U 0 0) (X.V 0 0) 1 (X.C 0 0) (X.D 0 0) 0] at h₂
  have hw := h.cubic (hF.contracts hU hV Known.one) h₁ (h₂.left (hd.contracts hC hD Known.zero))
  exact ⟨h.cubic (fun i j hij => hF i j (by omega)) hc hw,
    h.cubic (fun i j hij => hG i j (by omega)) (hm.right hw) hd⟩

end Heat.Helmholtz.Rational
