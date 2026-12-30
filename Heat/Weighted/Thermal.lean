module

public import Heat.Weighted.Geometry
public import Heat.Flows.Relabel
public import Heat.Flows.Temporal

@[expose] public section

/-! Reduction to the one-dimensional heat equation with diffusivity two.
Spanning requires two independent profile jets. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


abbrev Profile := ℝ → ℝ → ℝ

def heat (F : Profile) (c : ℝ) (t : ℝ) (p : Point) := H p * F t (s p) + c

def RegularProfile (F : Profile) (J I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ z ∈ J, ContDiffAt ℝ 2 (F t) z

def OneDim (F : Profile) (J I : Set ℝ) : Prop :=
  RegularProfile F J I ∧ ∀ t ∈ I, ∀ z ∈ J,
    HasDerivAt (fun τ => F τ z) (2 * deriv (deriv (F t)) z) t

def JetSpans (F : Profile) (I : Set ℝ) (z : ℝ) : Prop :=
  ∃ t ∈ I, ∃ u ∈ I, F t z * deriv (F u) z - deriv (F t) z * F u z ≠ 0

variable {B : Set Point} {p : Point} {I : Set ℝ} {F : Profile} {t : ℝ} {c : ℝ}

theorem smooth_heat (hp : p ∈ upper) (hf : ContDiffAt ℝ 2 (F t) (s p)) (c : ℝ) :
    ContDiffAt ℝ 2 (heat F c t) p :=
  ((smooth_H hp).mul (hf.comp _ (smooth_s hp))).add contDiffAt_const

theorem grad_heat (hp : p ∈ upper) (hf : ContDiffAt ℝ 2 (F t) (s p)) (c : ℝ) :
    gradient (heat F c t) p =
      F t (s p) • gradient H p + (H p * deriv (F t) (s p)) • gradient s p := by
  have h₁ := (smooth_H hp).differentiableAt (by decide)
  have h₂ := (smooth_s hp).differentiableAt (by decide)
  have h₃ := hf.differentiableAt (by decide)
  change gradient (fun x => H x * (F t ∘ s) x + c) p = _
  rw [grad_add (h₁.fun_mul (h₃.comp p h₂)) (differentiableAt_const _),
    grad_mul h₁ (h₃.comp p h₂),grad_scalar h₂ h₃,smul_smul]
  have h₀ : gradient (fun _ => c) p = 0 := by funext i; simp [gradient,coordinate]
  rw [h₀,add_zero]
  rfl

theorem lap_heat (hp : p ∈ upper) (hf : ContDiffAt ℝ 2 (F t) (s p)) (c : ℝ) :
    laplacian (heat F c t) p = H p * (2 * deriv (deriv (F t)) (s p)) := by
  have h₀ : laplacian (fun _ => c) p = 0 := by simp [laplacian,coordinate]
  have hs := smooth_s hp
  have hF := hf.comp p hs
  change laplacian (fun x => H x * (F t ∘ s) x + c) p = _
  rw [lap_add ((smooth_H hp).mul hF) contDiffAt_const,h₀,add_zero,
    lap_mul (smooth_H hp) hF,harmonic_H hp,lap_scalar hs hf,
    grad_scalar (hs.differentiableAt (by decide)) (hf.differentiableAt (by decide)),
    dotProduct_smul,smul_eq_mul,h_s hp,norm_s hp,lap_s hp]
  have hr := (r_pos hp).ne'
  field_simp
  ring

theorem basic_heat (hB : B ⊆ upper) (F : Profile) (t c : ℝ) :
    basicOnArcs H Q B (heat F c t) := by
  apply on_components
  intro x _ y hy e
  obtain ⟨hH,hQ⟩ := pair_eq_iff.mp e
  simp only [heat,hH,(same_pair (hB hy) hH).mp hQ]

theorem caloric (hB : B ⊆ upper) (h : OneDim F (s '' B) I) (c : ℝ) :
    CaloricOn B I (heat F c) := by
  intro t ht p hp
  have hm := mem_image_of_mem s hp
  have hf := h.1 t ht _ hm
  refine ⟨smooth_heat (hB hp) hf c,?_⟩
  rw [lap_heat (hB hp) hf]
  exact ((h.2 t ht _ hm).const_mul (H p)).add_const c

theorem caloric_iff (hB : B ⊆ upper) (hf : RegularProfile F (s '' B) I) :
    CaloricOn B I (heat F c) ↔ OneDim F (s '' B) I := by
  refine ⟨fun h => ⟨hf,?_⟩,fun h => caloric hB h c⟩
  rintro t ht _ ⟨p,hp,rfl⟩
  have hd := (h t ht p hp).2
  rw [lap_heat (hB hp) (hf t ht _ (mem_image_of_mem s hp))] at hd
  have hn := (H_pos (hB hp)).ne'
  have hx := (hd.sub_const c).div_const (H p)
  simpa only [heat,add_sub_cancel_right,mul_div_cancel_left₀ _ hn] using hx

theorem cross_heat (hp : p ∈ upper) {u : ℝ} (ht : ContDiffAt ℝ 2 (F t) (s p))
    (hu : ContDiffAt ℝ 2 (F u) (s p)) (c : ℝ) :
    (gradient (heat F c t) p ⨯₃ gradient (heat F c u) p) =
    (H p * (F t (s p) * deriv (F u) (s p) - deriv (F t) (s p) * F u (s p))) •
      (gradient H p ⨯₃ gradient s p) := by
  rw [grad_heat hp ht,grad_heat hp hu,cross_change]
  congr 1
  ring

lemma span_plane (hp : p ∈ upper) (hf : ∀ t ∈ I, ContDiffAt ℝ 2 (F t) (s p)) (c : ℝ) :
    Module.finrank ℝ (Submodule.span ℝ ((fun t => gradient (heat F c t) p) '' I)) ≤ 2 := by
  have hle : Submodule.span ℝ ((fun t => gradient (heat F c t) p) '' I) ≤
      Submodule.span ℝ {gradient H p,gradient s p} := by
    rw [Submodule.span_le]
    rintro _ ⟨t,ht,rfl⟩
    change gradient (heat F c t) p ∈ _
    rw [grad_heat hp (hf _ ht)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  exact (Submodule.finrank_mono hle).trans_eq (rank_of_regular (regular_Hs hp))

lemma spans_iff_cross {u : ℝ → Scalar}
    (hle : Module.finrank ℝ (Submodule.span ℝ ((fun t => gradient (u t) p) '' I)) ≤ 2) :
    Spanning u I p ↔ ∃ t ∈ I, ∃ v ∈ I, regular (u t) (u v) p := by
  constructor
  · intro h
    by_contra! hn
    by_cases hz : ∀ t ∈ I, gradient (u t) p = 0
    · exact no_span_line (u := u) (p := p) (g := ![1,0,0]) (by intro he; norm_num at he)
        (fun t ht => ⟨0,by rw [hz t ht,zero_smul]⟩) h
    push Not at hz
    obtain ⟨t,ht,ht'⟩ := hz
    apply no_span_line ht' _ h
    intro v hv
    have hc := hn _ ht _ hv
    rw [regular,ne_eq,not_not] at hc
    have he : gradient (u t) p ⨯₃ (gradient (u t) p ⨯₃ gradient (u v) p) = 0 := by
      rw [hc,map_zero]
    rw [cross_cross_eq_smul_sub_smul',sub_eq_zero] at he
    have hd : gradient (u t) p ⬝ᵥ gradient (u t) p ≠ 0 :=
      mt dotProduct_self_eq_zero.mp ht'
    refine ⟨(gradient (u t) p ⬝ᵥ gradient (u v) p) /
      (gradient (u t) p ⬝ᵥ gradient (u t) p),?_⟩
    apply smul_right_injective _ hd
    dsimp only
    rw [smul_smul,mul_div_cancel₀ _ hd,he]
  · rintro ⟨t,ht,v,hv,hr⟩
    have hsub : Submodule.span ℝ {gradient (u t) p,gradient (u v) p} ≤
        Submodule.span ℝ ((fun t => gradient (u t) p) '' I) :=
      Submodule.span_mono (pair_subset_iff.mpr ⟨⟨t,ht,rfl⟩,⟨v,hv,rfl⟩⟩)
    exact le_antisymm hle ((rank_of_regular hr).symm.trans_le (Submodule.finrank_mono hsub))

theorem spanning_iff (hp : p ∈ upper) (hf : ∀ t ∈ I, ContDiffAt ℝ 2 (F t) (s p)) :
    Spanning (heat F c) I p ↔ JetSpans F I (s p) := by
  rw [spans_iff_cross (span_plane hp hf c)]
  unfold JetSpans regular
  have hh := H_pos hp
  have hr : gradient H p ⨯₃ gradient s p ≠ 0 := regular_Hs hp
  refine exists_congr fun t => and_congr_right fun ht => exists_congr fun u =>
    and_congr_right fun hu => ?_
  rw [cross_heat hp (hf t ht) (hf u hu),ne_eq,smul_eq_zero,mul_eq_zero]
  simp only [hh.ne',hr,false_or,or_false]

end Heat.Weighted
