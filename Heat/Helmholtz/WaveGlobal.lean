module

public import Heat.Helmholtz.WaveSharp

@[expose] public section

/-! Application to actual Helmholtz triples. Outside a unique balanced pair the twelfth jet suffices. Otherwise a single complex amplitude encodes every possible next jet. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}

variable {B : Set Point} {a b f g h k : Scalar} {μ ν σ : ℝ}


def Amplitudes (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b f μ ν σ) :=
  ∃ w V : Direction, Isotropic w ∧ V ≠ 0 ∧ ∀ n ≥ 12,
    ∀ g h k, ∀ hu : Triple B g h k μ ν σ, Ordinary (input ho hx hu) →
      Agree n a b f g h k p → ∃! c : ℂ,
        pairing (n+1) (packet p w (n+1) (c • V)) =
          project p (n+1) (input ho hx hu) - project p (n+1) (input ho hx ht)

theorem amplitudes_of_single (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b f μ ν σ)
    {s : Invertible.Sheet (input ho hx ht)} (hs : Valid s) (hh : Single s) :
    Amplitudes ho hx ht := by
  obtain ⟨w,V,hw,hv,hk⟩ := hh.kernel hs
  obtain ⟨z,hz⟩ := usable hs
  refine ⟨w,V,hw,hv,?_⟩
  intro n hn g h k hu hm hj
  have he := actual_chosen ho hx ht hu hn hj ⟨s,hs⟩ hm z
  have hb := (exact_two hs hz hn hw hv hk).2.2
  obtain ⟨c,hc⟩ := hb.surjective ⟨_,he⟩
  refine ⟨c,congrArg Subtype.val hc,?_⟩
  intro d hd
  exact hb.injective ((Subtype.ext hd).trans hc.symm)

theorem unique (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b f μ ν σ) (hu : Triple B g h k μ ν σ)
    {s : Invertible.Sheet (input ho hx ht)} (hs : Valid s) (hv : Ordinary (input ho hx hu))
    (hn : ¬ Single s) (hj : Agree 12 a b f g h k p) :
    EqOn g a B ∧ EqOn h b B ∧ EqOn k f B := by
  obtain ⟨z,hz⟩ := usable hs
  have hh (m : ℕ) : Agree (12+m) a b f g h k p := by
    induction m with
    | zero => exact hj
    | succ m ih =>
      have he := actual_chosen ho hx ht hu (by omega : 12 ≤ 12+m) ih ⟨s,hs⟩ hv z
      rw [no_pair hs hz (by omega) hn,Submodule.mem_bot,sub_eq_zero] at he
      exact (separates ho hx ht hu ih).mp he
  have hl (n : ℕ) : Agree (n+3) a b f g h k p := by
    apply (agree_iff ho hx ht hu).mpr
    intro i
    exact restrict ((agree_iff ho hx ht hu).mp (hh n) i) (by omega)
  exact ⟨continue_jet (Reg.eigen_analytic ho ht.first) (Reg.eigen_analytic ho hu.first)
      hc hx (fun n => (hl n).1),
    continue_jet (Reg.eigen_analytic ho ht.second) (Reg.eigen_analytic ho hu.second)
      hc hx (fun n => (hl n).2.1),
    continue_jet (Reg.eigen_analytic ho ht.third) (Reg.eigen_analytic ho hu.third)
      hc hx (fun n => (hl n).2.2)⟩

end Heat.Helmholtz.Wave
