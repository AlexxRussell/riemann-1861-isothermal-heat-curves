module

public import Heat.Flows.TranslateProjection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {P : Model}

lemma four_ext (h₀ : v 0 = w 0) (h₁ : v 1 = w 1) (h₂ : v 2 = w 2) (h₃ : v 3 = w 3) :
    v = w := by
  funext i
  fin_cases i <;> assumption

theorem unique (h : Chart P B a b) (hc : IsConnected B)
    (he : EqOn (slice P a b v) (slice P a b w) B) : v = w := by
  obtain ⟨ho,hj⟩ := info h hc
  have hs : ∀ s ∈ a '' B, v 0 + v 1*s = w 0 + w 1*s ∧
      v 2 + v 3*P.shape s = w 2 + w 3*P.shape s := by
    rw [← fst_image a b]
    apply separate (w := fun s => v 0 + v 1*s) (v := fun s => v 2 + v 3*P.shape s)
      (p := fun s => w 0 + w 1*s) (q := fun s => w 2 + w 3*P.shape s)
      (Transnormal.image h hc.isPreconnected).1
    rintro _ ⟨x,hx,rfl⟩
    exact he hx
  obtain ⟨s,ht⟩ := hj.nonempty
  have h₀ : (fun y => v 0 + v 1*y) =ᶠ[𝓝 s] fun y => w 0 + w 1*y :=
    (ho.eventually_mem ht).mono fun _ hy => (hs _ hy).1
  have h₁ : (fun y => v 2 + v 3*P.shape y) =ᶠ[𝓝 s] fun y => w 2 + w 3*P.shape y :=
    (ho.eventually_mem ht).mono fun _ hy => (hs _ hy).2
  have ha := h₀.deriv_eq
  have hb := h₁.deriv_eq
  rw [d_left,d_left] at ha
  rw [d_right,d_right,mul_left_inj' (P.regular s)] at hb
  obtain ⟨hl,hm⟩ := hs s ht
  rw [ha] at hl
  rw [hb] at hm
  exact four_ext (add_right_cancel hl) ha (add_right_cancel hm) hb

/-- The Laplacian-stable spatial space has its four displayed modes
as a basis, for either interpretation of constancy along a fibre. -/
def coordinates (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E) :
    core h.dom E ≃ₗ[ℝ] Coeff 4 := by
  let F : Coeff 4 →ₗ[ℝ] core h.dom E :=
    { toFun := fun v => ⟨view B (slice P a b v),(mem_core h.dom).mpr (stable_slice h he v)⟩
      map_add' := by
        intro v w
        apply Subtype.ext
        funext x
        change slice P a b (v+w) x = slice P a b v x + slice P a b w x
        simp only [slice,form,Pi.add_apply]
        ring
      map_smul' := by
        intro r v
        apply Subtype.ext
        funext x
        change slice P a b (r • v) x = r * slice P a b v x
        simp only [slice,form,Pi.smul_apply,smul_eq_mul]
        ring }
  refine (LinearEquiv.ofBijective F ⟨?_,?_⟩).symm
  · exact fun _ _ e => unique h hc (view_eq.mp (congrArg Subtype.val e))
  intro w
  obtain ⟨v,hv⟩ := expansion h hc he (core_stable w)
  exact ⟨v,Subtype.ext ((view_eq.mpr hv.symm).trans (view_extend _))⟩

end Translation
end Transnormal
end Heat.Flows
