module

public import Heat.Helmholtz.InputsLineAtlas

@[expose] public section

/-! A bound on formal leading variations controls the number of analytic inputs. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Module (finrank)
variable [Fintype J] {u : J → Batch p} {w : J → ℝ}

variable {r : ℤ} {M : Ω → Sensors K J}

def Thin (a : K → Batch p) (u : J → Batch p) (M : Ω → Sensors K J) (n : ℕ) (x : Ω) :=
  Sees (variations a u x) (M x) ∧ finrank ℝ (variations a u x) ≤ n

def Ordinary (a : K → Batch p) (P : Ω → Prop) (L : Finset (LineChart a r n)) :=
  ∀ A, ∃ U, IsOpen U ∧ Dense U ∧ ∀ x, p x ∈ U → Fits a A x → P x → Hits L x

lemma fixed_tuple [Fintype K] (hl : Leads a u)
    (hm : Measures a u (Tilt a r) M) (b : Fin n → K) :
    ∃ L : Finset (LineChart a r n), Ordinary a (Enough a u M b) L := by
  let ρ : {x // Enough a u M b x} → Ω := Subtype.val
  have he : ∀ z, Enough a u M b (ρ z) := fun z => z.property
  obtain ⟨L,hL⟩ := line_atlas ρ (recoverable hl hm he)
  refine ⟨L,fun A => ?_⟩
  obtain ⟨U,ho,hd,hu⟩ := hL A
  exact ⟨U,ho,hd,fun x hx hf hp => hu ⟨x,hp⟩ hx hf⟩

theorem by_dimension [Fintype K] [Nonempty K] (hl : Leads a u)
    (hm : Measures a u (Tilt a r) M) (n : ℕ) :
    ∃ L : Finset (LineChart a r n), Ordinary a (Thin a u M n) L := by
  classical
  choose L hL using fun b : Fin n → K => fixed_tuple hl hm b
  refine ⟨Finset.univ.biUnion L,fun A => ?_⟩
  choose U ho hd hu using fun b => hL b A
  refine ⟨⋂ b, U b,isOpen_iInter_of_finite ho,dense_iInter_of_isOpen ho hd,fun x hx hf hp => ?_⟩
  obtain ⟨b,hb⟩ := choose_tests hp.1 hp.2
  obtain ⟨C,hC,hc⟩ := hu b x (mem_iInter.mp hx b) hf hb
  exact ⟨C,Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hC⟩,hc⟩

end Parametric

end Heat.Helmholtz.Rational
