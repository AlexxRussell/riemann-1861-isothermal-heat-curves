module

public import Heat.Helmholtz.RationalPull

@[expose] public section

/-! The leading chain rule holds up to known jets when the label rows are multiplied by spatial functions. -/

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

structure Tracked (s : I → Batch p) (n : ℕ) (X : Collection p) (F : ℕ → ℕ → Batch p) : Prop where
  coeff : ∀ i j m, i+j+m ≤ n → Jet s m (F i j)
  chain : ∀ i j m, i+j+m ≤ n → ∀ l, Jet s m
    (d l (F i j) - (F (i+1) j * d l X.a + F i (j+1) * d l X.b))

lemma Chart.tracked (hf : Chart X.a X.b F) (ha : Jet s n X.a) (hb : Jet s n X.b)
    (h : Prefix s n F) : Tracked s n X F := by
  constructor
  · intro i j m hm
    exact hf.jet (ha.le (k:=m) (by omega)) (hb.le (k:=m) (by omega)) h i j hm
  intro i j m hm l
  rw [hf,sub_self]
  exact Jet.zero

lemma Tracked.add (hf : Tracked s n X F) (hg : Tracked s n X G) : Tracked s n X (F+G) := by
  refine ⟨fun i j m hm => (hf.coeff i j m hm).add (hg.coeff i j m hm),?_⟩
  intro i j m hm l
  simp only [Pi.add_apply,d_add]
  convert (hf.chain i j m hm l).add (hg.chain i j m hm l) using 1
  ring

lemma Tracked.smul (hf : Tracked s n X F) (ha : Jet s (n+1) a) :
    Tracked s n X (a • F) := by
  refine ⟨fun i j m hm => (ha.le (k:=m) (by omega)).mul (hf.coeff i j m hm),?_⟩
  intro i j m hm l
  simp only [Pi.smul_apply,smul_eq_mul,d_mul]
  convert (((ha.lower l).le (k:=m) (by omega)).mul (hf.coeff i j m hm)).add
    ((ha.le (k:=m) (by omega)).mul (hf.chain i j m hm l)) using 1
  ring

def shift (l r : ℕ) (F : ℕ → ℕ → Batch p) := fun i j => F (i+l) (j+r)

lemma Tracked.shifted {l r : ℕ} (hf : Tracked s (n+(l+r)) X F) :
    Tracked s n X (shift l r F) := by
  refine ⟨fun i j m hm => hf.coeff (i+l) (j+r) m (by omega),?_⟩
  intro i j m hm t
  simpa only [shift,Nat.add_right_comm _ 1] using hf.chain (i+l) (j+r) m (by omega) t

def contract (a b c : Batch p) (F : ℕ → ℕ → Batch p) :=
  a • shift 2 0 F + (2*b) • shift 1 1 F + c • shift 0 2 F

lemma contract_at (a b c : Batch p) (F : ℕ → ℕ → Batch p) (i j : ℕ) :
    contract a b c F i j = a*F (i+2) j + 2*b*F (i+1) (j+1) + c*F i (j+2) := rfl

lemma Tracked.contracts (hf : Tracked s (n+2) X F) (ha : Jet s (n+1) a)
    (hb : Jet s (n+1) b) (hc : Jet s (n+1) c) :
    Tracked s n X (contract a b c F) :=
  (((Tracked.shifted (l:=2) (r:=0) hf).smul ha).add
    ((Tracked.shifted (l:=1) (r:=1) hf).smul (Jet.two.mul hb))).add
    ((Tracked.shifted (l:=0) (r:=2) hf).smul hc)

end Heat.Helmholtz.Rational
