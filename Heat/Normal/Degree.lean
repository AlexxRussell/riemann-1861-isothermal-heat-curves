module

public import Heat.Normal.Families
public import Heat.Normal.Quadratic

@[expose] public section

/-! Degree bookkeeping for the union of all six families. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

lemma degree_z : z.IsHomogeneous 1 := isHomogeneous_X ℝ _
lemma degree_ρ : ρ.IsHomogeneous 2 := Qxy ▸ homogeneous_Q Axy
lemma degree_R : R.IsHomogeneous 2 := Qid ▸ homogeneous_Q 1

lemma degree_num {p : Poly} {n : ℕ} (h : p.IsHomogeneous n)
    (m : ℕ) [m.AtLeastTwo] : ((ofNat(m) : Poly) * p).IsHomogeneous n := by
  simpa only [map_ofNat] using h.C_mul (ofNat(m) : ℝ)

lemma degree_realPart {v : Poly} {f : P ℂ} {n : ℕ} (h : realPart v f)
    (hf : f.IsHomogeneous n) : v.IsHomogeneous n := by
  apply IsHomogeneous.of_map (f := Complex.ofRealHom) Complex.ofReal_injective
  rw [h]
  exact (hf.add (hf.map bar)).C_mul _

lemma degree_q5 : q5.IsHomogeneous 2 :=
  degree_ρ.add (degree_num (degree_z.pow 2) 2)

lemma degree_q6 (t j : ℝ) : (q6 t j).IsHomogeneous 2 :=
  (((isHomogeneous_X_pow (0 : Ix) 2).C_mul _).add
    ((isHomogeneous_X_pow (1 : Ix) 2).C_mul _)).add ((degree_z.pow 2).C_mul _)

lemma degree_tail6 (t k : ℝ) : (tail6 t k).IsHomogeneous 4 :=
  ((((isHomogeneous_X_pow (0 : Ix) 2).mul (isHomogeneous_X_pow (1 : Ix) 2))).C_mul _).add
    ((degree_z.pow 4).C_mul _)

theorem First.degree {v : Poly} (h : First v) : v.IsHomogeneous 6 := by
  rcases h with ⟨k,p,hk,hp,rfl⟩ | ⟨hv,_⟩ | ⟨M,a,k,_,_,hk,rfl⟩ | ⟨a,b,c,d,rfl⟩
  · exact hk.1.add (degree_R.mul hp.1)
  · exact hv
  · exact hk.1.add (((homogeneous_Q M).pow 3).C_mul a)
  · have hu := degree_z.pow 2
    exact ((((degree_ρ.pow 3).C_mul a).add (((degree_ρ.pow 2).mul hu).C_mul b)).add
      (((hu.pow 2).mul degree_ρ).C_mul c)).add ((hu.pow 3).C_mul d)

theorem Second.degree {v : Poly} (h : Second v) : v.IsHomogeneous 6 := by
  rcases h with ⟨M,N,a,b,_,_,rfl⟩ | ⟨u,γ,M,_,_,hv⟩
  · exact (((homogeneous_Q M).pow 3).C_mul a).add (((homogeneous_Q N).pow 3).C_mul b)
  · exact degree_realPart hv (((homogeneous_Q M).pow 3).C_mul γ)

theorem Third.degree {v : Poly} (h : Third v) : v.IsHomogeneous 6 := by
  obtain ⟨M,N,a,δ,_,_,_,_,rfl⟩ := h
  exact ((homogeneous_Q M).pow 2).mul (((homogeneous_Q M).C_mul a).add (homogeneous_Q N))

theorem Fourth.degree {v : Poly} (h : Fourth v) : v.IsHomogeneous 6 := by
  obtain ⟨D,γ,hv⟩ := h
  exact degree_realPart hv (((((homogeneous_Q _).pow 3).C_mul D.c).sub
    (((homogeneous_Q _).pow 3).C_mul D.b)).C_mul γ)

theorem Fifth.degree {v : Poly} (h : Fifth v) : v.IsHomogeneous 6 := by
  rcases h with ⟨a,k,hk,rfl⟩ | ⟨a,p,hp,rfl⟩ | ⟨a,p,hp,rfl⟩ | ⟨a,p,hp,rfl⟩ | ⟨a,p,hp,rfl⟩
  · exact degree_R.mul (((degree_R.pow 2).C_mul a).add hk.1)
  · exact (degree_z.pow 2).mul (((degree_z.pow 4).C_mul a).add hp.1.1)
  · exact (degree_z.pow 3).mul (((degree_z.pow 3).C_mul a).add hp.1.1)
  · exact degree_ρ.mul (((degree_ρ.pow 2).C_mul a).add (degree_z.mul hp.1.1))
  · exact degree_q5.mul ((((degree_num (degree_ρ.pow 2) 3).add
      (degree_num (degree_q5.pow 2) 2)).C_mul a).add hp.1.1)

theorem Sixth.degree {v : Poly} (h : Sixth v) : v.IsHomogeneous 6 := by
  obtain ⟨t,j,_,rfl⟩ := h
  exact (degree_q6 t j).mul (((degree_q6 t j).pow 2).add (degree_tail6 t _))

theorem Listed.degree {v : Poly} (h : Listed v) : v.IsHomogeneous 6 := by
  rcases h with h | h | h | h | h | h <;> exact h.degree

theorem SixFamilies.degree {v : Poly} (h : SixFamilies v) : v.IsHomogeneous 6 := by
  obtain ⟨A,c,w,_,hw,rfl⟩ := h
  exact (hw.degree.aeval (lin A) (homogeneous_lin A)).C_mul c

end Heat.Normal
