module

public import Heat.Pencil.RealCubes
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace

@[expose] public section

/-! A real common orthogonal change of axes for a commuting pair. -/

noncomputable section
namespace Heat.Normal
open Matrix Module.End


section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {A B : V →ₗ[ℝ] V}

lemma restrict_basis {ι : Type*} [Fintype ι] (W : ι → Submodule ℝ V)
    (ho : OrthogonalFamily ℝ (fun i => W i) (fun i => (W i).subtypeₗᵢ))
    (hs : (⨆ i, W i) = ⊤) {n : ℕ} (hd : Module.finrank ℝ V = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ V) (f : Fin n → ι), ∀ i, b i ∈ W (f i) := by
  classical
  have hg : DirectSum.IsInternal W := by
    apply ho.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff]
    exact hs
  exact ⟨hg.subordinateOrthonormalBasis hd ho,
    fun i => hg.subordinateOrthonormalBasisIndex hd i ho,
    fun i => hg.subordinateOrthonormalBasis_subordinate hd i ho⟩

abbrev JointIndex (A B : V →ₗ[ℝ] V) := Eigenvalues B × Eigenvalues A

def jointSpace (A B : V →ₗ[ℝ] V) (e : JointIndex A B) :=
  eigenspace A e.2.val ⊓ eigenspace B e.1.val

lemma joint_cover (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (hab : Commute A B) : (⨆ i, jointSpace A B i) = ⊤ := by
  apply top_unique
  rw [← ha.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hb hab]
  refine iSup_le fun α => iSup_le fun β => ?_
  by_cases hα : eigenspace A α = ⊥
  · rw [hα,bot_inf_eq]; exact bot_le
  by_cases hβ : eigenspace B β = ⊥
  · rw [hβ,inf_bot_eq]; exact bot_le
  exact le_iSup (jointSpace A B) (⟨β,hasEigenvalue_iff.mpr hβ⟩,⟨α,hasEigenvalue_iff.mpr hα⟩)

omit [FiniteDimensional ℝ V] in
lemma joint_orthogonal (ha : A.IsSymmetric) (hb : B.IsSymmetric) :
    OrthogonalFamily ℝ (fun i => jointSpace A B i) (fun i => (jointSpace A B i).subtypeₗᵢ) := by
  unfold jointSpace
  refine OrthogonalFamily.of_pairwise ?_
  rintro i j hij v ⟨hv₁,hv₂⟩ w ⟨hw₁,hw₂⟩
  by_cases h : i.1.val = j.1.val
  · have k : i.2.val ≠ j.2.val := fun he => hij (Prod.ext (Subtype.ext h) (Subtype.ext he))
    exact ha.orthogonalFamily_eigenspaces.pairwise k hv₁ w hw₁
  · exact hb.orthogonalFamily_eigenspaces.pairwise h hv₂ w hw₂

/-- Index only actual eigenvalues so that the subordinate basis is a finite sum. -/
lemma common_basis (ha : A.IsSymmetric) (hb : B.IsSymmetric)
    (hab : Commute A B) {n : ℕ} (hd : Module.finrank ℝ V = n) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ V) (u w : Fin n → ℝ),
      (∀ i, b i ∈ eigenspace A (u i)) ∧ ∀ i, b i ∈ eigenspace B (w i) := by
  classical
  obtain ⟨b,f,h⟩ := restrict_basis (jointSpace A B) (joint_orthogonal ha hb) (joint_cover ha hb hab) hd
  exact ⟨b,fun i => (f i).2.val,fun i => (f i).1.val,fun i => (h i).1,fun i => (h i).2⟩

end

def columnChange (b : OrthonormalBasis Ix ℝ (EuclideanSpace ℝ Ix)) :
    Matrix.unitaryGroup Ix ℝ :=
  ⟨(EuclideanSpace.basisFun Ix ℝ).toBasis.toMatrix b.toBasis,
    (EuclideanSpace.basisFun Ix ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩

lemma column_change_apply (b : OrthonormalBasis Ix ℝ (EuclideanSpace ℝ Ix)) (i j : Ix) :
    columnChange b i j = b j i := rfl

lemma change_diagonal {b : OrthonormalBasis Ix ℝ (EuclideanSpace ℝ Ix)}
    {T : Mat ℝ} {f : Ix → ℝ} (h : ∀ j, b j ∈ eigenspace T.toEuclideanLin (f j)) :
    Diagonalized (columnChange b) T := by
  have eq : T*(columnChange b : Mat ℝ) = (columnChange b : Mat ℝ)*diagonal f := by
    ext i j
    rw [Matrix.mul_diagonal,mul_comm,column_change_apply]
    have hj : T *ᵥ ⇑(b j) = f j • ⇑(b j) := congrArg (fun v : EuclideanSpace ℝ Ix => ⇑v)
      (Module.End.mem_eigenspace_iff.mp (h j))
    simpa only [Matrix.mul_apply,column_change_apply,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul] using congrFun hj i
  have hu : star (columnChange b : Mat ℝ) = (columnChange b : Mat ℝ)ᵀ :=
    conjTranspose_eq_transpose_of_trivial _
  exact ⟨f,by rw [transform,← hu,Matrix.mul_assoc,eq,← Matrix.mul_assoc,
    Unitary.coe_star_mul_self,Matrix.one_mul]⟩

lemma joint_diagonal {M N : Mat ℝ} (hm : Sym M) (hn : Sym N) (he : M*N = N*M) :
    ∃ A : Mat ℝ, Orth A ∧ Diagonalized A M ∧ Diagonalized A N := by
  have hm' : M.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_iff_isSymm.mpr hm.trans)
  have hn' : N.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_iff_isSymm.mpr hn.trans)
  have hc : Commute M.toEuclideanLin N.toEuclideanLin := by
    change M.toLpLin 2 2 ∘ₗ N.toLpLin 2 2 = N.toLpLin 2 2 ∘ₗ M.toLpLin 2 2
    rw [← toLpLin_mul_same,← toLpLin_mul_same,he]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ Ix) = 3 := finrank_euclideanSpace
  obtain ⟨b,u,w,hu,hw⟩ := common_basis hm' hn' hc hd
  have hb : star (columnChange b : Mat ℝ) = (columnChange b : Mat ℝ)ᵀ :=
    conjTranspose_eq_transpose_of_trivial _
  exact ⟨columnChange b,by rw [Orth,← hb]; exact Unitary.coe_mul_star_self _,
    change_diagonal hu,change_diagonal hw⟩

end Heat.Normal
