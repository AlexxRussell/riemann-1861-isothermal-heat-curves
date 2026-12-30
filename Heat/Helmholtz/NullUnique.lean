module

public import Heat.Helmholtz.NullOrdinary

@[expose] public section

/-! Uniqueness of the ordered normal form on the horizontal projection. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol

variable {x : Point} {a b c : Scalar} {B : Set Point} {α β d γ α' β' d' γ' : ℝ}
    {h k : ℂ → ℂ}

lemma Form.exponent_first (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    coordinate 2 a x = α*a x := by
  have he : a =ᶠ[𝓝 x] firstMode α h := (ho.eventually_mem hx).mono hf.first
  rw [coord_congr he,hf.first _ hx]
  exact coord_two ..

lemma Form.exponent_second (hf : Form B a b c α β d γ h) (ho : IsOpen B) (hx : x ∈ B) :
    coordinate 2 b x = β*b x := by
  have he : b =ᶠ[𝓝 x] fun z => d*secondMode β h z := (ho.eventually_mem hx).mono hf.second
  have ha := (mode_analytic imCLM β (hf.analytic _ hx)).differentiableAt
  have hd : coordinate 2 (fun z => d*secondMode β h z) x = d*coordinate 2 (secondMode β h) x :=
    ((partial_at' ha 2).const_mul d).deriv
  rw [coord_congr he,hd,secondMode,coord_two,hf.second _ hx,secondMode]
  ring

lemma Form.scale_unique (hf : Form B a b c α β d γ h) (hg : Form B a b c α β d' γ' k)
    (ho : IsOpen B) (hx : x ∈ B) : d = d' := by
  have he := (hf.mode_ratio ho hx).symm.trans (hg.mode_ratio ho hx)
  have hn := hf.horizontal_ne ho hx
  have h₁ := mul_right_cancel₀ hn he
  have hw : (weight (α-β) x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  exact Complex.ofReal_injective (mul_left_cancel₀ I_ne_zero (mul_right_cancel₀ hw h₁))

theorem Form.unique (hf : Form B a b c α β d γ h) (hg : Form B a b c α' β' d' γ' k)
    (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty) :
    α = α' ∧ β = β' ∧ d = d' ∧ γ = γ' ∧ EqOn h k (Hol.proj '' B) := by
  have hv := (hf.rank ho hc hn).1
  obtain ⟨x,hx,hx'⟩ := varying_witness hv.1
  obtain ⟨y,hy,hy'⟩ := varying_witness hv.2.1
  obtain ⟨z,hz,hz'⟩ := varying_witness hv.2.2
  have ha : α = α' := mul_right_cancel₀ hx'
    ((hf.exponent_first ho hx).symm.trans (hg.exponent_first ho hx))
  have hb : β = β' := mul_right_cancel₀ hy'
    ((hf.exponent_second ho hy).symm.trans (hg.exponent_second ho hy))
  subst α'
  subst β'
  have hd := hf.scale_unique hg ho hx
  subst d'
  have hh := (hf.third _ hz).symm.trans (hg.third _ hz)
  rw [mul_assoc,mul_assoc γ'] at hh
  have hm : a z*b z ≠ 0 := by
    intro e
    exact hz' (by rw [hf.third _ hz,mul_assoc,e,mul_zero])
  refine ⟨rfl,rfl,rfl,mul_right_cancel₀ hm hh,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  apply Complex.ext
  · exact mul_left_cancel₀ (Real.exp_ne_zero (α*w 2)) ((hf.first _ hw).symm.trans (hg.first _ hw))
  exact mul_left_cancel₀ (Real.exp_ne_zero (β*w 2))
    (mul_left_cancel₀ hf.scale ((hf.second _ hw).symm.trans (hg.second _ hw)))

end Heat.Helmholtz.Null
