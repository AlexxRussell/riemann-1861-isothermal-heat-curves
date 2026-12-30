module

public import Heat.Helmholtz.RationalJet

@[expose] public section

/-! Label derivatives tracked under a pair of analytic maps. The Laplacian of a label function needs only second label derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {F H : ℕ → ℕ → Batch p}

def Chart (a b : Batch p) (F : ℕ → ℕ → Batch p) :=
  ∀ l r i, d i (F l r) = F (l+1) r * d i a + F l (r+1) * d i b

def Prefix (s : I → Batch p) (n : ℕ) (F : ℕ → ℕ → Batch p) :=
  ∀ l r, l+r ≤ n → Known (readAt p) s (F l r)

lemma Chart.jet (hf : Chart a b F) (ha : Jet s k a) (hb : Jet s k b) (h : Prefix s n F)
    (l r : ℕ) (he : l+r+k ≤ n) : Jet s k (F l r) := by
  induction k generalizing l r with
  | zero => exact h l r he
  | succ k ih =>
    refine Jet.up (h l r (by omega)) fun i => ?_
    rw [hf]
    exact ((ih ha.down hb.down (l+1) r (by omega)).mul (ha.lower i)).add
      ((ih ha.down hb.down l (r+1) (by omega)).mul (hb.lower i))

lemma Chart.lap (h : Chart a b F) :
    Rational.lap (F 0 0) = F 1 0*Rational.lap a + F 0 1*Rational.lap b +
      F 2 0*gram a a + 2*F 1 1*gram a b + F 0 2*gram b b := by
  funext x
  have ht : Recovery.Tracks (a x) (b x) (fun l r => F l r x) :=
    fun l r i => congrFun (h l r i) x
  simp only [Pi.add_apply,Pi.mul_apply,Pi.ofNat_apply,gram_value]
  exact Singular.track_lap ht

lemma Chart.lap_jet (hf : Chart a b F) (ha : Jet s 2 a) (hb : Jet s 2 b)
    (hl : Jet s 1 (Rational.lap a)) (hr : Jet s 1 (Rational.lap b))
    (h : Prefix s 3 F) : Jet s 1 (Rational.lap (F 0 0)) := by
  rw [hf.lap]
  have hh := hf.jet ha.down hb.down h
  have h₂ : Jet s 1 2 := Jet.fixed Known.two (d_const p (fun _ => 2)) _
  have h₀ := ((hh 1 0 (by decide)).mul hl).add ((hh 0 1 (by decide)).mul hr)
  have h₁ := h₀.add ((hh 2 0 (by decide)).mul (ha.gram ha))
  exact (h₁.add ((h₂.mul (hh 1 1 (by decide))).mul (ha.gram hb))).add
    ((hh 0 2 (by decide)).mul (hb.gram hb))

end Heat.Helmholtz.Rational
