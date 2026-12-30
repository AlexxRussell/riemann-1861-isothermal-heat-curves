module

public import Heat.Helmholtz.RationalComplex

@[expose] public section

/-! Taking a spatial derivative preserves descent. The imaginary weight itself is never assumed to be readable. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

open Elliptic (Q emb G ev)

variable {w : Batch p} {F G' T : ComplexBatch p} {X : Collection p}

lemma Clear.lower (hf : Clear s (n+1) w F) (hw : Scale s (n+1) w) (i : Fin 3) :
    Clear s n w (fun x => G (F x) i) := by
  refine ⟨hf.real.lower i,?_⟩
  change Jet s n (w*d i (im F))
  apply (Jet.two.mul hw.square.down).cancel ((good_two _).mul (hw.unit.mul hw.unit))
  convert ((Jet.two.mul hw.square.down).mul (hf.imag.lower i)).sub
    ((hw.square.lower i).mul hf.imag.down) using 1
  rw [d_mul,d_mul]
  ring

lemma Clear.push (hf : Clear s n w F) (hw : Scale s (n+1) w)
    (hD : ∀ i, Clear s n w (fun x => G (F x) i)) : Clear s (n+1) w F := by
  refine ⟨Jet.up hf.real.base fun i => (hD i).real,Jet.up hf.imag.base fun i => ?_⟩
  have ht : Jet s n (w*d i (im F)) := (hD i).imag
  apply (Jet.two.mul hw.square.down).cancel ((good_two _).mul (hw.unit.mul hw.unit))
  convert ((Jet.two.mul hw.square.down).mul ht).add
    ((hw.square.lower i).mul hf.imag) using 1
  rw [d_mul,d_mul]
  ring

lemma Clear.root (hf : Clear s n w F) (hw : Scale s (n+1) w)
    (hr : RegularQ F) (h : Clear s (n+1) w (F*F)) : Clear s (n+1) w F := by
  apply hf.push hw
  intro i
  have h₂ : RegularQ (2 : ComplexBatch p) := fun x => by rw [Pi.ofNat_apply,map_ofNat];norm_num
  have ht := hw.le (Nat.le_succ n)
  apply hf.cancel ht hr
  apply Clear.two.cancel ht h₂
  convert h.lower hw i using 1
  funext x
  simp only [Pi.mul_apply,Pi.ofNat_apply,Elliptic.G_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Heat.Helmholtz.Rational
