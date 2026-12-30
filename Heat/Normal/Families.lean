module

public import Heat.Normal.Complex
public import Heat.Normal.Weights

@[expose] public section

/-!
# Six explicit normal-form families for real homogeneous sextics

A real symmetric idempotent represents the orthogonal projection onto its
range. Independent harmonic parameters have their degree and harmonicity
specified directly. The planar condition is independence of the third variable.
-/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

def First (v : Poly) : Prop :=
  (∃ k h : Poly, Solid 6 k ∧ Solid 4 h ∧ v = k + R*h) ∨
  (v.IsHomogeneous 6 ∧ pderiv 2 v = 0) ∨
  (∃ (M : Mat ℝ) (a : ℝ) (k : Poly),
    Proj M ∧ M ≠ 0 ∧ Solid 6 k ∧ v = k + C a * Q M^3) ∨
  ∃ a b c d : ℝ,
    v = C a * ρ^3 + C b * (ρ^2 * z^2) + C c * ((z^2)^2 * ρ) + C d * (z^2)^3

def Second (v : Poly) : Prop :=
  (∃ (M N : Mat ℝ) (a b : ℝ), Proj M ∧ Proj N ∧ v = C a * Q M^3 + C b * Q N^3) ∨
  ∃ (u : Ix → ℂ) (γ : ℂ) (M : Mat ℂ), u ⬝ᵥ u ≠ 0 ∧
    (M = onto u ∨ M = 1 - onto u) ∧ realPart v (C γ * Q M^3)

def Third (v : Poly) : Prop :=
  ∃ (M N : Mat ℝ) (a δ : ℝ), Proj M ∧ Sym N ∧
    (δ = 1 ∨ δ = 0 ∨ δ = 1/2) ∧ M*N + N*M = (2*δ) • N ∧
    v = Q M^2 * (C a * Q M + Q N)

def Fourth (v : Poly) : Prop :=
  ∃ (D : NullPlane) (γ : ℂ), realPart v (D.form γ)

def Fifth (v : Poly) : Prop :=
  (∃ (a : ℝ) (k : Poly), Solid 4 k ∧ v = R * (C a * R^2 + k)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 4 h ∧ v = z^2 * (C a * z^4 + h)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 3 h ∧ v = z^3 * (C a * z^3 + h)) ∨
  (∃ (a : ℝ) (h : Poly), Planar 3 h ∧ v = ρ * (C a * ρ^2 + z*h)) ∨
  ∃ (a : ℝ) (h : Poly), Planar 4 h ∧ v = fifth a h

def Sixth (v : Poly) : Prop :=
  ∃ t j : ℝ, (j = 1 ∨ j = 2) ∧ v = sixth t j

def Listed (v : Poly) : Prop :=
  First v ∨ Second v ∨ Third v ∨ Fourth v ∨ Fifth v ∨ Sixth v

/-- A scalar multiple of a listed form in some orthonormal coordinates. -/
def SixFamilies (v : Poly) : Prop :=
  ∃ (A : Mat ℝ) (c : ℝ) (w : Poly), Orth A ∧ Listed w ∧ v = C c * rotate A w

theorem First.sound {v : Poly} (h : First v) : Admissible v := by
  rcases h with ⟨k,p,hk,hp,rfl⟩ | ⟨_,hv⟩ | ⟨M,a,k,hM,_,hk,rfl⟩ | ⟨a,b,c,d,rfl⟩
  · exact first_harmonics hk hp
  · exact binary hv
  · exact harmonic_projection M hM a k hk.2
  · exact axial a b c d

theorem Second.sound {v : Poly} (h : Second v) : Admissible v := by
  rcases h with ⟨M,N,a,b,hM,hN,rfl⟩ | ⟨u,γ,M,hu,hM,hv⟩
  · exact projection_pair M N a b hM hN
  · apply complex_projection M _ γ hv
    rcases hM with rfl | rfl
    · exact onto_proj u hu
    · exact (onto_proj u hu).complement

theorem Third.sound {v : Poly} (h : Third v) : Admissible v := by
  obtain ⟨M,N,a,δ,hM,hN,_,he,rfl⟩ := h
  exact jordan_family M N a δ hM hN he

theorem Fourth.sound {v : Poly} (h : Fourth v) : Admissible v := by
  obtain ⟨D,γ,hv⟩ := h
  exact null_plane D γ hv

theorem Fifth.sound {v : Poly} (h : Fifth v) : Admissible v := by
  rcases h with ⟨a,k,hk,rfl⟩ | ⟨a,p,hp,rfl⟩ | ⟨a,p,hp,rfl⟩ | ⟨a,p,hp,rfl⟩ | ⟨a,p,hp,rfl⟩
  · exact spherical a hk
  · exact planar_four a hp
  · exact planar_three a hp
  · exact axial_three a hp
  · exact fifth_family a hp

theorem Sixth.sound {v : Poly} (h : Sixth v) : Admissible v := by
  obtain ⟨t,j,hj,rfl⟩ := h
  exact sixth_family t j hj

theorem Listed.sound {v : Poly} (h : Listed v) : Admissible v := by
  rcases h with h | h | h | h | h | h <;> exact h.sound

theorem SixFamilies.sound {v : Poly} (h : SixFamilies v) : Admissible v := by
  obtain ⟨A,c,w,hA,hw,rfl⟩ := h
  exact (hw.sound.rotate_by A hA).scale c

theorem rotate_one (v : Poly) : rotate 1 v = v := by
  induction v using MvPolynomial.induction_on with
  | C a => simp [rotate]
  | add f g hf hg => rw [map_add, hf, hg]
  | mul_X p i hp =>
    rw [map_mul, hp]
    simp [rotate, lin, Matrix.one_apply]

theorem Listed.direct {v : Poly} (h : Listed v) : SixFamilies v :=
  ⟨1, 1, v, by simp [Orth], h, by rw [rotate_one, map_one, one_mul]⟩

theorem First.direct {v : Poly} (h : First v) : SixFamilies v :=
  Listed.direct (Or.inl h)

end Heat.Normal
