module

public import Heat.Pencil.Transport

@[expose] public section

/-! A real normal vector to a diagonal pencil and the nonzero cross pairing. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

def dualVec {K : Type} [Field K] (u : Ix → K) : (Ix → K) →ₗ[K] K where
  toFun v := ∑ i, v i * u i
  map_add' x y := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

def combo (u w : Ix → ℂ) : (ℂ × ℂ) →ₗ[ℂ] (Ix → ℂ) where
  toFun t := t.1 • u + t.2 • w
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c a := by simp [smul_add,mul_smul]

lemma real_normal (a b : Ix → ℝ) : ∃ ν : Ix → ℝ, ν ≠ 0 ∧
    (∑ i, ν i * a i) = 0 ∧ (∑ i, ν i * b i) = 0 := by
  let φ := (dualVec a).prod (dualVec b)
  have h : ¬ Function.Injective φ := by
    intro hi
    have e := LinearMap.finrank_le_finrank_of_injective hi
    simp [Ix,Module.finrank_prod] at e
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨ν,he,hne⟩ := h
  exact ⟨ν,hne,congrArg Prod.fst he,congrArg Prod.snd he⟩

def RealPair (u w : Ix → ℂ) : Prop :=
    ((∀ i, bar (u i) = u i) ∧ (∀ i, bar (w i) = w i)) ∨ (∀ i, bar (u i) = w i)

lemma complex_zero (ν : Ix → ℝ) (u : Ix → ℂ)
    (hr : (∑ i, ν i * (u i).re) = 0) (hi : (∑ i, ν i * (u i).im) = 0) :
    ∑ i, (ν i : ℂ)*u i = 0 := by
  apply Complex.ext <;> simp [Complex.re_sum,Complex.im_sum,hr,hi]

lemma RealPair.normal {u w : Ix → ℂ} (h : RealPair u w) : ∃ ν : Ix → ℝ, ν ≠ 0 ∧
    (∑ i, (ν i : ℂ)*u i) = 0 ∧ (∑ i, (ν i : ℂ)*w i) = 0 := by
  rcases h with ⟨hu,hw⟩ | h
  · obtain ⟨ν,hν,he,hf⟩ := real_normal (fun i => (u i).re) (fun i => (w i).re)
    have hi {v : Ix → ℂ} (h : ∀ i, bar (v i) = v i) : ∑ i, ν i * (v i).im = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨a,ha⟩ := Complex.conj_eq_iff_real.mp (h i)
      simp [ha]
    exact ⟨ν,hν,complex_zero ν u he (hi hu),complex_zero ν w hf (hi hw)⟩
  obtain ⟨ν,hν,he,hf⟩ := real_normal (fun i => (u i).re) (fun i => (u i).im)
  have hu := complex_zero ν u he hf
  refine ⟨ν,hν,hu,?_⟩
  have hw := congrArg bar hu
  simpa only [map_sum,map_mul,map_zero,h,show ∀ r : ℝ, bar (r:ℂ) = r by simp [bar]] using hw

lemma combo_injective {u w : Ix → ℂ} (hw : w ≠ 0) (h : ∀ t : ℂ, u ≠ t • w) :
    Function.Injective (combo u w) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨a,b⟩ e
  change a • u+b • w = 0 at e
  have ha : a = 0 := by
    by_contra hn
    have e' : a • u = (-b) • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left e
    apply h (a⁻¹*(-b))
    rw [mul_smul,← e',inv_smul_smul₀ hn]
  rw [ha,zero_smul,zero_add] at e
  exact Prod.ext ha ((smul_eq_zero.mp e).resolve_right hw)

lemma combo_range {u w : Ix → ℂ} (hw : w ≠ 0) (h : ∀ t : ℂ, u ≠ t • w)
    {ν : Ix → ℝ} (hne : ν ≠ 0) (hu : ∑ i, (ν i : ℂ)*u i = 0)
    (hw' : ∑ i, (ν i : ℂ)*w i = 0) :
    LinearMap.range (combo u w) = LinearMap.ker (dualVec (fun i => (ν i : ℂ))) := by
  let φ := dualVec (fun i => (ν i : ℂ))
  have hn : φ ≠ 0 := by
    intro he
    apply hne
    funext i
    have e := LinearMap.congr_fun he (Pi.single i 1)
    simpa [φ,dualVec,Pi.single_apply] using e
  have h₁ : φ u = 0 := by simpa only [φ,dualVec,LinearMap.coe_mk,AddHom.coe_mk,mul_comm] using hu
  have h₂ : φ w = 0 := by simpa only [φ,dualVec,LinearMap.coe_mk,AddHom.coe_mk,mul_comm] using hw'
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    change φ (a • u+b • w) = 0
    rw [map_add,map_smul,map_smul,h₁,h₂,smul_zero,smul_zero,zero_add]
  change Module.finrank ℂ (LinearMap.ker φ) ≤ _
  have hlt := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (mt LinearMap.ker_eq_top.mp hn))
  rw [LinearMap.finrank_range_of_inj (combo_injective hw h)]
  simp [Ix,Module.finrank_prod] at hlt ⊢
  omega

lemma pairing {u w : Ix → ℂ} {ν : Ix → ℝ} (hw : w ≠ 0) (hi : ∀ t : ℂ, u ≠ t • w)
    (hn : ν ≠ 0) (hu : ∑ i, (ν i : ℂ)*u i = 0) (hw' : ∑ i, (ν i : ℂ)*w i = 0)
    (h : ¬Within (diagonal u) (diagonal w) (jordan (diagonal u) (diagonal w))) :
    ∑ i, (ν i : ℂ)*u i*w i ≠ 0 := by
  intro he
  apply h
  have he' : (fun i => u i*w i) ∈ LinearMap.range (combo u w) := by
    rw [combo_range hw hi hn hu hw',LinearMap.mem_ker]
    change ∑ i, (u i*w i)*(ν i : ℂ) = 0
    simpa only [mul_assoc,mul_comm,mul_left_comm] using he
  obtain ⟨⟨a,b⟩,e⟩ := he'
  change a • u+b • w = fun i => u i*w i at e
  refine ⟨2*a,2*b,?_⟩
  ext i j
  by_cases h' : i = j
  · subst j
    have e' := congrFun e i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e'
    simp only [jordan,Matrix.add_apply,diagonal_mul_diagonal,diagonal_apply_eq,
      Matrix.smul_apply,smul_eq_mul]
    linear_combination -2*e'
  · simp [jordan,diagonal_mul_diagonal,diagonal_apply_ne _ h']

end Heat.Normal
