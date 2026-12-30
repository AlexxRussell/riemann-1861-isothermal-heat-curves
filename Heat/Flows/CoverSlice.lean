module

public import Heat.Flows.CoverWitness
public import Heat.Flows.Profile
public import Heat.Flows.HeatPoly
public import Heat.Flows.Temporal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cover

open Quadratic

variable {B : Set Point} {I : Set ℝ} {t : ℝ} {u : ℝ → Scalar} {x : Point}
    {F : Labels → ℝ} {v : Scalar}

lemma base_basic (h : basicOnFibres a b B v) : basicOnFibres p z B v := by
  intro x hx y hy he
  exact h x hx y hy (pair_eq_iff.mpr (projects (B := B)
    (x := y) (y := x) ⟨hx,pair_eq_iff.mp he⟩).2)

lemma base_lap (hi : IsOpen I) (hu : CaloricOn B I u)
    (hb : ∀ s ∈ I, basicOnFibres a b B (u s)) (ht : t ∈ I) :
    basicOnFibres p z B (laplacian (u t)) := by
  intro x hx y hy he
  have hh : (fun s => u s x) =ᶠ[𝓝 t] fun s => u s y := by
    filter_upwards [hi.mem_nhds ht] with s hs
    exact base_basic (hb s hs) x hx y hy he
  exact (hu _ ht _ hx).2.unique ((hu _ ht _ hy).2.congr_of_eventuallyEq hh)

structure Slice (B : Set Point) (v : Scalar) (F : Labels → ℝ) : Prop where
  smooth : ∀ q ∈ pair p z '' B, ContDiffAt ℝ 2 F q
  value : ∀ x ∈ B, v x = F (pair p z x)
  basic : basicOnFibres p z B (laplacian v)

lemma slice_exists (ho : IsOpen B) (hi : IsOpen I) (hu : CaloricOn B I u)
    (hb : ∀ s ∈ I, basicOnFibres a b B (u s)) (ht : t ∈ I) :
    ∃ F, Slice B (u t) F := by
  obtain ⟨f,hf,he⟩ := global_profile ho (fun _ _ => Separation.mode_a.1.contDiffAt)
    (fun _ _ => harmonic_z.1.contDiffAt) (fun x _ => base_regular x)
    (fun _ hx => (hu t ht _ hx).1) (base_basic (hb t ht))
  exact ⟨f,hf,he,base_lap hi hu hb ht⟩

lemma Slice.local_eq (h : Slice B v F) (ho : IsOpen B) (hx : x ∈ B) :
    v =ᶠ[𝓝 x] F ∘ pair p z := by
  filter_upwards [ho.mem_nhds hx] with w hw
  exact h.value w hw

lemma Slice.lap (h : Slice B v F) (ho : IsOpen B) (hx : x ∈ B) :
    laplacian v x =
      normal F (pair p z x) 0 * exp (x 0)^2 + normal F (pair p z x) 2 := by
  have hf := h.smooth _ (mem_image_of_mem _ hx)
  rw [lap_congr (h.local_eq ho hx),lap_chain Separation.mode_a.1.contDiffAt
    harmonic_z.1.contDiffAt hf]
  have hd : drift p z x = 0 := by
    funext i
    fin_cases i <;> simp [drift,pair,p,Separation.mode_a.2,harmonic_z.2]
  rw [hd,map_zero,add_zero,cover_gram,dot₃]
  simp


theorem Slice.horizontal (h : Slice B v F) (ho : IsOpen B) {q : Labels}
    (hq : q ∈ pair p z '' B) : normal F q 0 = 0 := by
  obtain ⟨x,hx,rfl⟩ := hq
  obtain ⟨y,hy,hne⟩ := Quadratic.variation (base_ranks ho hx).2
  have he := pair_eq_iff.mpr hy.2
  have hh := h.basic _ hy.1 _ hx he
  rw [h.lap ho hy.1,h.lap ho hx,he] at hh
  by_contra hn
  apply hne
  rw [cover_gram,cover_gram,mul_left_cancel₀ hn (add_right_cancel hh)]

theorem Slice.vertical (h : Slice B v F) (ho : IsOpen B) (hx : x ∈ B) :
    laplacian v x = coordinate 2 (coordinate 2 v) x := by
  have hf := h.smooth _ (mem_image_of_mem _ hx)
  have he : coordinate 2 v =ᶠ[𝓝 x] coordinate 2 (F ∘ pair p z) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact coord_congr (h.local_eq ho hy) 2
  have hd : pair (coordinate 2 p) (coordinate 2 z) x = e₂ := by
    rw [Separation.da.dz,dz.dz]
    rfl
  have h₀ : pair (coordinate 2 (coordinate 2 p)) (coordinate 2 (coordinate 2 z)) x = 0 := by
    rw [Separation.da.dz,dz.dz]
    funext i
    fin_cases i <;> simp [pair,coordinate]
  rw [h.lap ho hx,h.horizontal ho (mem_image_of_mem _ hx),zero_mul,zero_add,
    coord_congr he,second_chain Separation.mode_a.1.contDiffAt harmonic_z.1.contDiffAt hf,
    hd,h₀,map_zero,add_zero]
  rfl

end Cover
end Heat.Flows
