module

public import Heat.Helmholtz.NullGerm

@[expose] public section

/-! The quotient rule for the field of fractions of analytic spatial germs. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


abbrev Frac (p : Point) := FractionRing (germs p)
variable {p : Point}

def incl : germs p →+* Frac p := algebraMap _ _

def C (p : Point) : ℝ →+* Frac p := incl.comp (const p)

lemma incl_inj : Function.Injective (incl (p := p)) := IsFractionRing.injective _ _

@[simp] lemma incl_ne {g : germs p} : incl g ≠ 0 ↔ g ≠ 0 := map_ne_zero_iff _ incl_inj

instance instCharZero (p : Point) : CharZero (Frac p) := by
  apply charZero_of_inj_zero
  intro n h
  have h' : C p n = C p 0 := by simpa using h
  exact Nat.cast_eq_zero.mp ((C p).injective h')

lemma frac_rep (f : Frac p) : ∃ g h : germs p, h ≠ 0 ∧ f * incl h = incl g := by
  obtain ⟨g,h,hh,hg⟩ := IsFractionRing.div_surjective (germs p) f
  have hn := mem_nonZeroDivisors_iff_ne_zero.mp hh
  exact ⟨g,h,hn,(eq_div_iff (incl_ne.mpr hn)).mp hg.symm⟩

lemma exist_dir (v : Point) (f : Frac p) :
    ∃ d : Frac p, ∀ g h : germs p, f * incl h = incl g →
      d * incl h + f * incl (diff v h) = incl (diff v g) := by
  obtain ⟨a,b,hb,he⟩ := frac_rep f
  let d := (incl (diff v a) - f * incl (diff v b)) / incl b
  have hd : d * incl b = incl (diff v a) - f * incl (diff v b) :=
    div_mul_cancel₀ _ (incl_ne.mpr hb)
  refine ⟨d,?_⟩
  intro g h hz
  have hm : a*h = g*b := by
    apply incl_inj
    rw [map_mul,map_mul,← he,← hz]
    ring
  have ht := congrArg (fun r => incl (diff v r)) hm
  simp only [diff_mul,map_add,map_mul] at ht
  apply mul_right_cancel₀ (incl_ne.mpr hb)
  linear_combination incl h * hd + ht + incl (diff v h) * he - incl (diff v b) * hz

def dir (v : Point) (f : Frac p) := (exist_dir v f).choose

lemma quotient_rule (v : Point) {f : Frac p} {g h : germs p} (he : f * incl h = incl g) :
    dir v f * incl h + f * incl (diff v h) = incl (diff v g) :=
  (exist_dir v f).choose_spec g h he

@[simp] lemma dir_incl (v : Point) (g : germs p) :
    dir v (incl g) = incl (diff v g) := by
  have hh := quotient_rule v (show incl g * incl (1:germs p) = incl g by simp)
  have h₁ : diff v (1:germs p) = 0 := by simpa using diff_const (p := p) v 1
  simpa [h₁] using hh

@[simp] lemma dir_C (v : Point) (a : ℝ) : dir v (C p a) = 0 := by
  change dir v (incl (const p a)) = 0
  rw [dir_incl,diff_const,map_zero]

@[simp] lemma dir_zero (v : Point) : dir v (0 : Frac p) = 0 := by
  simpa using dir_C (p := p) v 0

@[simp] lemma dir_one (v : Point) : dir v (1 : Frac p) = 0 := by
  simpa using dir_C (p := p) v 1

@[simp] lemma dir_add (v : Point) (f g : Frac p) : dir v (f+g) = dir v f + dir v g := by
  obtain ⟨a,b,hb,hf⟩ := frac_rep f
  obtain ⟨s,t,ht,hg⟩ := frac_rep g
  have e₁ : f*incl (b*t) = incl (a*t) := by rw [map_mul,map_mul,← mul_assoc,hf]
  have e₂ : g*incl (b*t) = incl (b*s) := by rw [map_mul,map_mul,mul_left_comm,hg]
  have e := quotient_rule v (show (f+g)*incl (b*t) = incl (a*t+b*s) by rw [map_add,add_mul,e₁,e₂])
  rw [diff_add,map_add,← quotient_rule v e₁,← quotient_rule v e₂] at e
  apply mul_right_cancel₀ (incl_ne.mpr (mul_ne_zero hb ht))
  linear_combination e

@[simp] lemma dir_mul (v : Point) (f g : Frac p) : dir v (f*g) = dir v f * g + f * dir v g := by
  obtain ⟨a,b,hb,hf⟩ := frac_rep f
  obtain ⟨s,t,ht,hg⟩ := frac_rep g
  have e := quotient_rule v (show f*g*incl (b*t) = incl (a*s) by
    rw [map_mul,map_mul,← hf,← hg]
    ring)
  simp only [diff_mul,map_mul,map_add] at e
  rw [← quotient_rule v hf,← quotient_rule v hg,← hf,← hg] at e
  apply mul_right_cancel₀ (incl_ne.mpr (mul_ne_zero hb ht))
  rw [map_mul]
  linear_combination e

@[simp] lemma dir_neg (v : Point) (f : Frac p) : dir v (-f) = -dir v f := by
  have h := dir_add v (-f) f
  rw [neg_add_cancel,dir_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

@[simp] lemma dir_sub (v : Point) (f g : Frac p) : dir v (f-g) = dir v f - dir v g := by
  simp [sub_eq_add_neg]

@[simp] lemma dir_two (v : Point) : dir v (2 : Frac p) = 0 := by
  simpa only [map_ofNat] using dir_C (p := p) v 2

@[simp] lemma dir_sq (v : Point) (f : Frac p) : dir v (f^2) = 2*f*dir v f := by
  rw [pow_two,dir_mul]
  ring

lemma dir_comm (v w : Point) (f : Frac p) : dir v (dir w f) = dir w (dir v f) := by
  obtain ⟨a,b,hb,hf⟩ := frac_rep f
  have h₁ := congrArg (dir v) (quotient_rule w hf)
  have h₂ := congrArg (dir w) (quotient_rule v hf)
  simp only [dir_add,dir_mul,dir_incl,comm w v] at h₁ h₂
  apply mul_right_cancel₀ (incl_ne.mpr hb)
  linear_combination h₁-h₂

end Heat.Helmholtz.Null
