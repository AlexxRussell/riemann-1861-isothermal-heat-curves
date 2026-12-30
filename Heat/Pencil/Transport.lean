module

public import Heat.Pencil.Products

@[expose] public section

/-! Real and complex matrix transport through orthogonal changes of variables. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

variable {K : Type} [Field K]

def transform (A M : Mat K) : Mat K := Aᵀ * M * A

lemma transform_add (A M N : Mat K) : transform A (M+N) = transform A M + transform A N := by
  rw [transform,transform,transform,Matrix.mul_add,Matrix.add_mul]

lemma transform_sub (A M N : Mat K) : transform A (M-N) = transform A M - transform A N := by
  rw [transform,transform,transform,Matrix.mul_sub,Matrix.sub_mul]

lemma transform_scale (A M : Mat K) (c : K) : transform A (c • M) = c • transform A M := by
  rw [transform,transform,Matrix.mul_smul,Matrix.smul_mul]

lemma transform_mul {A : Mat K} (ha : Orth A) (M N : Mat K) :
    transform A (M*N) = transform A M * transform A N := by
  unfold transform
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc A Aᵀ,show A*Aᵀ = 1 from ha,Matrix.one_mul]

lemma transform_jordan {A : Mat K} (ha : Orth A) (M N : Mat K) :
    transform A (jordan M N) = jordan (transform A M) (transform A N) := by
  rw [jordan,jordan,transform_add,transform_mul ha,transform_mul ha]

lemma transform_inverse {A : Mat K} (ha : Orth A) (M : Mat K) :
    transform Aᵀ (transform A M) = M := by
  rw [transform,transform,transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,
    show A*Aᵀ = 1 from ha,Matrix.one_mul,Matrix.mul_assoc,show A*Aᵀ = 1 from ha,Matrix.mul_one]

lemma transform_inj {A : Mat K} (ha : Orth A) : Function.Injective (transform A) :=
  Function.LeftInverse.injective (show Function.LeftInverse (transform Aᵀ) (transform A) from
    transform_inverse ha)

lemma transform_solution {A : Mat K} (ha : Orth A) {M N : Mat K} {a b : K}
    (e : M*M = a • M + b • N) :
    transform A M * transform A M = a • transform A M + b • transform A N := by
  rw [← transform_mul ha,e,transform_add,transform_scale,transform_scale]

lemma transform_within {A : Mat K} (ha : Orth A) {M N S : Mat K} :
    Within (transform A M) (transform A N) (transform A S) ↔ Within M N S := by
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨a,b,transform_inj ha (by rw [e,transform_add,transform_scale,transform_scale])⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨a,b,by rw [transform_add,transform_scale,transform_scale]⟩

lemma Sym.transform_by {M : Mat K} (hm : Sym M) (A : Mat K) : Sym (transform A M) := by
  apply Sym.of_trans
  rw [transform,transpose_mul,transpose_mul,transpose_transpose,hm.trans,Matrix.mul_assoc]

abbrev cm (M : Mat ℝ) : Mat ℂ := M.map Complex.ofRealHom

lemma cm_inj : Function.Injective cm := by
  intro M N h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun A : Mat ℂ => A i j) h)

lemma cm_Q (M : Mat ℝ) : cx (Q M) = Q (cm M) := by simp [Q,lin,cx,cm]

lemma cm_sym {M : Mat ℝ} (hm : Sym M) : Sym (cm M) := fun i j => by simp [cm,hm i j]

lemma cm_mul (M N : Mat ℝ) : cm (M*N) = cm M * cm N := by
  ext i j
  simp [cm,Matrix.mul_apply]

lemma cm_add (M N : Mat ℝ) : cm (M+N) = cm M + cm N := by
  ext i j
  simp [cm]

lemma cm_scale (M : Mat ℝ) (a : ℝ) : cm (a • M) = (a : ℂ) • cm M := by
  ext i j
  simp [cm]

lemma cm_transpose (M : Mat ℝ) : cm Mᵀ = (cm M)ᵀ := by ext; rfl

lemma cm_transform (A M : Mat ℝ) : cm (transform A M) = transform (cm A) (cm M) := by
  rw [transform,transform,cm_mul,cm_mul,cm_transpose]

lemma cm_orth {A : Mat ℝ} (ha : Orth A) : Orth (cm A) := by
  rw [Orth,← cm_transpose,← cm_mul,show A*Aᵀ = 1 from ha]
  ext i j
  simp [cm,Matrix.one_apply]

lemma cm_rotate (A : Mat ℝ) (v : Poly) : cx (rotate A v) = rotate (cm A) (cx v) := by
  induction v using MvPolynomial.induction_on with
  | C c => rw [rotate_C,cx,map_C,rotate_C]
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    have ex : rotate A (X i) = lin A i := MvPolynomial.aeval_X _ _
    have ex' : rotate (cm A) (X i) = lin (cm A) i := MvPolynomial.aeval_X _ _
    rw [ex,show cx (X i) = X i from MvPolynomial.map_X _ _,ex']
    simp [lin,cm,cx]

lemma cm_within {M N T : Mat ℝ} (hm : Sym M) (hn : Sym N) (ht : Sym T)
    (h : Within (cm M) (cm N) (cm T)) : Within M N T := by
  have e := h.plane
  rw [← cm_Q,← cm_Q,← cm_Q] at e
  exact Within.of_plane hm hn ht e.real

lemma cm_independent {M N : Mat ℝ} {v : Poly} (w : MatrixPencil v M N)
    (c : ℂ) : cm M ≠ c • cm N := by
  intro e
  apply w.base.complexify.linear_independent c
  rw [cm_Q,cm_Q,e,Q_scale]

lemma cm_cubes {v : Poly} {M N : Mat ℂ} {l m : ℂ}
    (e : cx v = C l*Q M^3 + C m*Q N^3) (A : Mat ℝ) :
    cx (rotate A v) =
      C l*Q (transform (cm A) M)^3 + C m*Q (transform (cm A) N)^3 := by
  rw [cm_rotate,e]
  simp only [map_add,map_mul,map_pow,rotate_C,rotate_Q,transform]

end Heat.Normal
