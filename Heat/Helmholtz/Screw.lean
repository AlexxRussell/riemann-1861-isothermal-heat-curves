module

public import Heat.Helmholtz.Sheet
public import Heat.Helmholtz.Rigidity

@[expose] public section

/-! Unit-speed translations, rotations off their axes, and screws with nonzero
pitch. Each axis is represented by its closest point to the origin and a unit vector. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

inductive Generator where
  | translation (d : Point)
  | screw (o w : Point) (pitch : ℝ)

namespace Generator

variable {B : Set Point} {d w x : Point} {q : ℝ} {g : Generator} {f : Scalar}

def Admissible (B : Set Point) : Generator → Prop
  | .translation d => d ⬝ᵥ d = 1
  | .screw o w q => w ⬝ᵥ w = 1 ∧ w ⬝ᵥ o = 0 ∧
    (q ≠ 0 ∨ ∀ x ∈ B, w ⨯₃ (x-o) ≠ 0)

def linear : Generator → Point
  | .translation d => d
  | .screw o w q => q • w - w ⨯₃ o

def angular : Generator → Point
  | .translation _ => 0
  | .screw _ w _ => w

def velocity (g : Generator) := motion g.linear g.angular

@[simp] lemma translation_velocity (d x : Point) : (translation d).velocity x = d := by
  simp [velocity,linear,angular,motion]

lemma screw_velocity (o w : Point) (q : ℝ) (x : Point) :
    (screw o w q).velocity x = q • w + w ⨯₃ (x-o) := by
  simp only [velocity,linear,angular,motion,map_sub]
  abel

lemma Admissible.nonzero (h : g.Admissible B) : g.linear ≠ 0 ∨ g.angular ≠ 0 := by
  cases g with
  | translation d =>
    left
    change d ⬝ᵥ d = 1 at h
    rintro (hd : d = 0)
    simp [hd] at h
  | screw o w q =>
    right
    have he := h.1
    rintro (hw : w = 0)
    simp [hw] at he

lemma Admissible.free (h : g.Admissible B) (hx : x ∈ B) : g.velocity x ≠ 0 := by
  cases g with
  | translation d =>
    rw [translation_velocity]
    exact h.nonzero.resolve_right (by simp [angular])
  | screw o w q =>
    rw [screw_velocity]
    intro he
    have hz := congrArg (fun v => w ⬝ᵥ v) he
    simp only [dotProduct_add,dotProduct_smul,h.1,smul_eq_mul,mul_one,
      dot_self_cross,add_zero,dotProduct_zero] at hz
    have hs := h.2.2.resolve_left (not_ne_iff.mpr hz)
    rw [hz,zero_smul,zero_add] at he
    exact hs x hx he

lemma unit_form (hw : w ⬝ᵥ w = 1) (hn : ∀ x ∈ B, motion d w x ≠ 0) :
    ∃ g : Generator, g.Admissible B ∧ g.velocity = motion d w := by
  let o := w ⨯₃ d
  let q := w ⬝ᵥ d
  have he : (screw o w q).velocity = motion d w := by
    funext x
    simp only [velocity,linear,angular,motion,o,q,cross_cross_eq_smul_sub_smul',
      hw,one_smul]
    abel
  refine ⟨screw o w q,⟨hw,dot_self_cross _ _,?_⟩,he⟩
  by_cases h : q = 0
  · right
    intro x hx
    have hn' := hn x hx
    rw [← he,screw_velocity,h,zero_smul,zero_add] at hn'
    exact hn'
  exact Or.inl h

theorem of_motion (hn : ∀ x ∈ B, motion d w x ≠ 0) (hb : B.Nonempty) :
    ∃ g : Generator, g.Admissible B ∧ ∃ s : ℝ, s ≠ 0 ∧
      ∀ x, g.velocity x = s • motion d w x := by
  by_cases hw : w = 0
  · obtain ⟨x,hx⟩ := hb
    have hd : d ≠ 0 := by simpa [motion,hw] using hn x hx
    refine ⟨translation (normalize d),unit_normalize hd,_,inv_ne_zero
      (sqrt_pos_of_pos (dot_pos hd)).ne',?_⟩
    intro x
    simp [motion,hw,normalize]
  let s := (√(w ⬝ᵥ w))⁻¹
  have hs : s ≠ 0 := inv_ne_zero (sqrt_pos_of_pos (dot_pos hw)).ne'
  have hv (x : Point) : motion (s • d) (normalize w) x = s • motion d w x := by
    simp [motion,normalize,s,smul_add]
  have hn' (x) (hx : x ∈ B) : motion (s • d) (normalize w) x ≠ 0 := by
    rw [hv]
    exact smul_ne_zero hs (hn x hx)
  obtain ⟨g,ha,he⟩ := unit_form (unit_normalize hw) hn'
  exact ⟨g,ha,s,hs,fun x => by rw [he,hv]⟩

end Generator

end Heat.Helmholtz
