module

public import Heat.Helmholtz.BiWaveDisplay

@[expose] public section

/-! The same four-input charts recover every transnormal constant-mode pair on a dense open set. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

open Ray (Path atWord jet_word)
variable {Ω : Type} {p : Ω → Point} {x : Ω}
  {D : Bundle p} {v : Ends Slot → ℝ}

open Realize (Send Transfer)
open ConstantMode (Pair Local Distinct Guard)
open Line (evaluate)
variable {o : Point} {a b : germs o} {μ ν σ c t : ℝ}

open Fiber.Envelope (shear shear_ana)
variable {T : Slot → germs o} {y : Slot → ℝ}
  {I : Type} {s : I → Batch Seed.center} {φ : Transfer s o} {q : Seed}

open ConstantMode (gate guardAt constants gaps)
open Parametric (field first_order)

open Parametric (Menu LineChart FirstOrder GeneratesGuarded Certifies)
variable {r : ℤ} {C : LineChart (state data) r 4}
  {P : Poly (FirstOrder Slot)} {L : Menu (state data) 4}

open Fibre (Shows)
variable {A B Z R Y : Scalar} {B₀ : Set Point}

def Recovers (P : Poly (FirstOrder Slot)) (L : Menu (state data) 4)
    (A B : Scalar) (μ ν σ c t : ℝ) (o : Point) :=
  ∃ j, ∃ C ∈ L j, ∃ z v, ∃ ψ : C.Map o, C.Passes P z v ∧ C.chart.Solves z v ψ ∧
    let T := C.out ψ
    Shows A (decodeA T) ∧ Shows B (decodeB T) ∧
      labels (evaluate o ∘ T) = ![μ,ν,σ,c] ∧ evaluate o (T (rate 4)) = t

lemma generic_of_dense {U : Set Point} (ho : IsOpen B₀) (hU : IsOpen U) (hd : Dense U) :
    Generic B₀ (· ∈ U) := by
  refine ⟨B₀ ∩ U,ho.inter hU,inter_subset_left,?_,fun _ h => h.2⟩
  intro x hx
  rw [mem_closure_iff_frequently]
  exact ((mem_closure_iff_frequently.mp (hd x)).and_eventually
    (ho.eventually_mem hx)).mono fun _ h => ⟨h.2,h.1⟩

theorem Charts.cover (h : Charts P L) (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ht : Triple B₀ A B Z μ ν σ) (hr : pairRank B₀ A B = 3)
    (hz : ∀ x ∈ B₀, Z x = c) (hk : t ≠ 0)
    (hd : ¬ Active B₀ (shear A B t) (speedSq (shear A B t))) :
    Generic B₀ (Recovers P L A B μ ν σ c t) := by
  obtain ⟨U,hU,hu,hx⟩ := h.2 (display A B μ ν σ c t)
  have hw := ConstantMode.generic_wedge ho hc ht hr
  refine ((generic_of_dense ho hU hu).and hw).imp ?_
  intro x hB h'
  have ha := Reg.eigen_analytic ho ht.first x hB
  have hb := Reg.eigen_analytic ho ht.second x hB
  have hP := ConstantMode.of_global ho ht hr hz hB h'.2 ha hb
  have hf := shear_ana ha hb t
  have hn := Cylinder.shear_nonzero ha hb ((ConstantMode.guard_at ha hb).mp hP.regular).1 t
  have hd' := dependent_basic ho hB hf (anaDot (anaGrad hf) (anaGrad hf)) hn hd
  let q := create ha hb hP hk hd'
  obtain ⟨j,C,hC,z,v,ψ,hg,hψ,he⟩ := hx q h'.1 (fit ha hb hP hk hd') trivial
  refine ⟨j,C,hC,z,v,ψ,hg,hψ,?_⟩
  change C.out ψ = project q at he
  change Shows A (decodeA (C.out (o:=q.center) ψ)) ∧ Shows B (decodeB (C.out ψ)) ∧
    labels (evaluate q.center ∘ C.out ψ) = ![μ,ν,σ,c] ∧
    evaluate q.center (C.out ψ (rate 4)) = t
  rw [he,decode_left,decode_right]
  exact ⟨⟨ha,rfl⟩,⟨hb,rfl⟩,funext fun i => by fin_cases i <;> rfl,rfl⟩

end BiWave

end Heat.Helmholtz.Rational
