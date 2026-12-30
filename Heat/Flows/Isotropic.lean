module

public import Heat.Flows.Chart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! A C² function whose Hessian is a scalar matrix throughout a
neighbourhood has locally constant Hessian. The proof uses only C²
regularity, reducing the two diagonal entries to single-variable derivatives. -/

lemma constant_on_interval {I : Set ℝ} {f : ℝ → ℝ} (ho : IsOpen I)
    (hc : IsPreconnected I) (hd : ∀ t ∈ I, HasDerivAt f 0 t) :
    ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  intro x hx y hy
  exact ho.is_const_of_deriv_eq_zero hc
    (fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hd _ ht).deriv) hx hy

lemma label_rectangle {q : Labels} {P : Labels → Prop} (h : ∀ᶠ z in 𝓝 q, P z) :
    ∃ U V : Set ℝ, IsOpen U ∧ IsPreconnected U ∧ q 0 ∈ U ∧
      IsOpen V ∧ IsPreconnected V ∧ q 1 ∈ V ∧ ∀ x ∈ U, ∀ y ∈ V, P ![x,y] := by
  let f : ℝ × ℝ → Labels := fun p => ![p.1,p.2]
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hf : f (q 0,q 1) = q := by funext i; fin_cases i <;> rfl
  have he : ∀ᶠ w in 𝓝 (q 0,q 1), P (f w) :=
    cf.continuousAt.eventually (by rwa [hf])
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨l,r,hlr,hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨b,t,hbt,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp hv
  exact ⟨Ioo l r,Ioo b t,isOpen_Ioo,isPreconnected_Ioo,hlr,
    isOpen_Ioo,isPreconnected_Ioo,hbt,fun x hx y hy =>
      huv (show (x,y) ∈ u ×ˢ v from ⟨hl hx,hb hy⟩)⟩

set_option maxHeartbeats 650000 in
lemma gradient_dir {F : Labels → ℝ} {γ : ℝ → Labels} {v : Labels} {x : ℝ}
    (hf : ContDiffAt ℝ 2 F (γ x)) (h : HasDerivAt γ v x) (e : Labels) :
    HasDerivAt (fun t => fderiv ℝ F (γ t) e) (Hess F (γ x) v e) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) (γ x) := hf.fderiv_right (by norm_num)
  have he := ((hd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt x h).clm_apply
    (hasDerivAt_const x e)
  simp only [Function.comp_def,map_zero,add_zero] at he
  exact he

lemma first_dir {x y : ℝ} {F : Labels → ℝ} (hf : ContDiffAt ℝ 2 F ![x,y]) (e : Labels) :
    HasDerivAt (fun t => fderiv ℝ F ![t,y] e) (Hess F ![x,y] e₁ e) x := by
  have h : HasDerivAt (fun t => ![t,y] : ℝ → Labels) e₁ x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_id' x
    · exact hasDerivAt_const _ _
  exact gradient_dir hf h e

lemma second_dir {x y : ℝ} {F : Labels → ℝ} (hf : ContDiffAt ℝ 2 F ![x,y]) (e : Labels) :
    HasDerivAt (fun t => fderiv ℝ F ![x,t] e) (Hess F ![x,y] e₂ e) y := by
  have h : HasDerivAt (fun t => ![x,t] : ℝ → Labels) e₂ y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id' y
  exact gradient_dir hf h e

theorem scalar_hess_locally_constant {F : Labels → ℝ} {q : Labels}
    (hf : ContDiffAt ℝ 2 F q)
    (h : ∀ᶠ z in 𝓝 q, normal F z 0 = normal F z 2 ∧ normal F z 1 = 0) :
    ∀ᶠ z in 𝓝 q, normal F z 0 = normal F q 0 := by
  have hs : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ 2 F z ∧
      Hess F z e₁ e₁ = Hess F z e₂ e₂ ∧
      Hess F z e₁ e₂ = 0 ∧ Hess F z e₂ e₁ = 0 := by
    filter_upwards [hf.eventually (by decide),h] with z hz he
    have hsym : Hess F z e₁ e₂ = Hess F z e₂ e₁ :=
      (hz.isSymmSndFDerivAt (by simp)).eq e₁ e₂
    have hz' : Hess F z e₁ e₂ + Hess F z e₂ e₁ = 0 := he.2
    exact ⟨hz,he.1,by linarith,by linarith⟩
  obtain ⟨U,V,ho,hc,hu,ho',hc',hv,H⟩ := label_rectangle hs
  have hf₁ (x) (hx : x ∈ U) := constant_on_interval ho' hc'
    (f := fun y => fderiv ℝ F ![x,y] e₁)
    (fun y hy => (second_dir (H x hx y hy).1 e₁).congr_deriv (H x hx y hy).2.2.2)
  have hf₂ (y) (hy : y ∈ V) := constant_on_interval ho hc
    (f := fun x => fderiv ℝ F ![x,y] e₂)
    (fun x hx => (first_dir (H x hx y hy).1 e₂).congr_deriv (H x hx y hy).2.2.1)
  have h₁ : ∀ᶠ z in 𝓝 q, z 0 ∈ U :=
    (continuous_apply 0).continuousAt (ho.mem_nhds hu)
  have h₂ : ∀ᶠ z in 𝓝 q, z 1 ∈ V :=
    (continuous_apply 1).continuousAt (ho'.mem_nhds hv)
  filter_upwards [h₁,h₂] with z hx hy
  have h₃ : (fun x => fderiv ℝ F ![x,z 1] e₁) =ᶠ[𝓝 (z 0)] fun x =>
      fderiv ℝ F ![x,q 1] e₁ := by
    filter_upwards [ho.mem_nhds hx] with x hx'
    exact hf₁ x hx' _ hy _ hv
  have h₄ : (fun y => fderiv ℝ F ![z 0,y] e₂) =ᶠ[𝓝 (q 1)] fun y =>
      fderiv ℝ F ![q 0,y] e₂ := by
    filter_upwards [ho'.mem_nhds hv] with y hy'
    exact hf₂ y hy' _ hx _ hu
  have ht := h₃.deriv_eq
  have ht' := h₄.deriv_eq
  rw [(first_dir (H _ hx _ hy).1 e₁).deriv,(first_dir (H _ hx _ hv).1 e₁).deriv] at ht
  rw [(second_dir (H _ hx _ hv).1 e₂).deriv,(second_dir (H _ hu _ hv).1 e₂).deriv] at ht'
  have he (w : Labels) : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
  change Hess F z e₁ e₁ = Hess F q e₁ e₁
  have hf' := ht.trans ((H _ hx _ hv).2.1.trans (ht'.trans (H _ hu _ hv).2.1.symm))
  rwa [he z,he q] at hf'


end Heat.Flows
