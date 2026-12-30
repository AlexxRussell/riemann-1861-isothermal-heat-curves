module

public import Heat.Normal.Householder

@[expose] public section

/-! The case of at least two distinct poles is binary over the reals. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma Fixed.descend {u : Ix → ℂ} {v : Poly} (h : Fixed u (cx v)) (w : Ix → ℝ)
    (a b : ℂ) (e : ∀ i, (w i : ℂ) = a * u i + b * bar (u i)) : Fixed w v := by
  apply inj_cx
  calc
    cx (directional w v) =
        C a * directional u (cx v) + C b * conjP (directional u (cx v)) := by
      rw [directional,directional,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hd : conjP (pderiv i (cx v)) = pderiv i (cx v) := by
        rw [conjP,← pderiv_map]
        rw [show MvPolynomial.map bar (cx v) = cx v from conj_cx _]
      rw [map_mul,map_mul,hd]
      simp only [cx,conjP,map_C,Complex.ofRealHom_eq_coe,e,map_add,map_mul,pderiv_map]
      ring
    _ = cx 0 := by rw [show directional u (cx v) = 0 from h,map_zero,mul_zero,mul_zero,
      add_zero,map_zero]

theorem fixed_complex_binary {v : Poly} (hv : v.IsHomogeneous 6) {u : Ix → ℂ}
    (hu : u ≠ 0) (h : Fixed u (cx v)) : SixFamilies v := by
  by_cases hr : (fun i => (u i).re) = 0
  · have him : (fun i => (u i).im) ≠ 0 := by
      intro hi
      apply hu
      funext i
      exact Complex.ext (congrFun hr i) (congrFun hi i)
    apply fixed_binary hv him
    apply h.descend _ (2 * Complex.I)⁻¹ (-(2 * Complex.I)⁻¹)
    intro i
    rw [Complex.im_eq_sub_conj]
    change (u i - bar (u i)) / _ = _
    ring
  · apply fixed_binary hv hr
    apply h.descend _ (2:ℂ)⁻¹ (2:ℂ)⁻¹
    intro i
    rw [Complex.re_eq_add_conj]
    change (u i + bar (u i)) / _ = _
    ring

theorem PrimitivePair.binary {v p q : Poly} (u : PrimitivePair v p q)
    (hv : v.IsHomogeneous 6) (hq : q.IsHomogeneous 2) (hn : q ≠ 0)
    {t s : Option ℂ} (ht : u.support t) (hs : u.support s) (hne : t ≠ s) :
    SixFamilies v := by
  have ft := polar_ne u.den u.independent t
  have fs := polar_ne u.den u.independent s
  have hft := (polar_degree u.degA u.degB t).totalDegree ft
  have hfs := (polar_degree u.degA u.degB s).totalDegree fs
  obtain ⟨l,k,hl,hk,a,b,c,i,j,hq',hf,hg⟩ :=
    split_quadric (cx_ne hn) ((hq.map _).totalDegree (cx_ne hn))
      ft (hft.symm ▸ u.positive) fs (hfs.symm ▸ u.positive)
      (polar_coprime (cx_coprime u.coprime) hne) (u.support_dvd ht) (u.support_dvd hs)
  obtain ⟨w,hw,hwl,hwk⟩ := two_affine l k hl hk
  have hwt : Fixed w (polarForm (cx u.A) (cx u.B) t) := hf.symm ▸ (hwl.pow i).scale b
  have hws : Fixed w (polarForm (cx u.A) (cx u.B) s) := hg.symm ▸ (hwk.pow j).scale c
  obtain ⟨ha,hb⟩ := polar_elim (Fixed w) Fixed.add (fun h d => h.scale d) hne hwt hws
  apply fixed_complex_binary hv hw
  apply ha.presentation hb _ u.second_eq
  rw [map_pow,hq']
  exact ((hwl.mul hwk).scale a).pow 3

end Heat.Normal
