module

public import Heat.Flows.FlatSpan

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Snapshot Heat.Helmholtz
variable {B U : Set Point} {a b l m : Scalar} {x : Point} {E : Point → Point → Prop}
    {I : Set ℝ} {t s : ℝ} {M N : Law}


theorem wave_witness (ho : IsOpen B) (hx : x ∈ B)
    (hl : EigenOn B l 0) (hm : EigenOn B m 1)
    (hd : descends B E l) (he : descends B E m) (hr : regular l m x) :
    Cyclic.Witness B E x 2 roots (by decide) (column l m) := by
  have ha := Reg.eigen_analytic ho hl
  have hb := Reg.eigen_analytic ho hm
  have h₀ : (fun y => column l m y 0) = wave l m 0 := by funext y; simp [column,wave]
  constructor
  · intro i
    fin_cases i
    · exact ⟨fun y hy => (ha _ hy).add (hb _ hy),fun y hy z hz e =>
        congrArg₂ (· + ·) (hd y hy z hz e) (he y hy z hz e)⟩
    exact ⟨hb,he⟩
  · change regular (fun y => column l m y 0) m x
    rw [h₀]
    have hm' : gradient m x = (0:ℝ) • gradient l x + (1:ℝ) • gradient m x := by simp
    exact (regular_transform (wave_grad (ha _ hx) (hb _ hx) 0) hm').mpr ⟨by norm_num,hr⟩
  · intro y hy i
    rw [companion_roots]
    fin_cases i
    · change laplacian (fun z => column l m z 0) y = m y
      rw [h₀,wave_lap ho hl hm hy,exp_zero,one_mul]
    change laplacian m y = m y
    rw [hm.2 y hy,one_mul]
  · rw [first_wave]
    exact ⟨wave_heat ho hl hm,fun t _ => wave_basic hd he t⟩
  rw [first_wave]
  filter_upwards [ho.eventually_mem hx,Cyclic.near (ha _ hx) (hb _ hx) hr] with y hy hr'
  exact fun _ hi hn => wave_spans (ha _ hy) (hb _ hy) hr' hi hn

/-- Two independent initial gradients at distinct frequencies give
a minimal companion system and a real solution spanning on every interval. -/
theorem Family.witness (h : Family a b x B M N) (ho : IsOpen B)
    (hx : x ∈ B) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hr : regular a b x) (he : Six.Pencil.Fits B a b E) :
    ∃ H, Cyclic.Witness B E x 2 roots (by decide) H := by
  obtain ⟨l,hl,hd,_,hg⟩ := h.mode hx ha hb 0 0 1 0
  obtain ⟨m,hm,hd',_,hg'⟩ := h.mode hx ha hb 1 0 0 1
  exact ⟨column l m,wave_witness ho hx hl hm
    (fun y hy z hz e => hd y hy z hz (he.upper _ hy _ hz e))
    (fun y hy z hz e => hd' y hy z hz (he.upper _ hy _ hz e))
    ((regular_transform hg hg').mpr ⟨by norm_num,hr⟩)⟩

end Flat
end Reduced
end Heat.Flows
