module

public import Heat.Helmholtz.NullProfile

@[expose] public section

/-! Three horizontal tests suffice to detect nonproportional Gram variation along the fibre. -/

noncomputable section
namespace Heat.Helmholtz.Symbol
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Bivariate (step step_analytic step_second)


variable {x : Point} {a b : Scalar} {B : Set Point} {c : Scalar} {μ ν ρ : ℝ}

def deviation (a b : Scalar) (x : Point) := gram a b x ⨯₃ first a b x

lemma deviation_ne_regular (hn : deviation a b x ≠ 0) : regular a b x := by
  apply first_regular
  intro h
  exact hn (by rw [deviation,h,map_zero])

lemma deviation_nonzero (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν ρ) (hr : RankCase B a b c 3) :
    Generic B (fun x => deviation a b x ≠ 0) := by
  have ha := Reg.eigen_analytic ho ht.first
  have hb := Reg.eigen_analytic ho ht.second
  have hd : AnalyticOnNhd ℝ (deviation a b) B := fun x hx =>
    anaCross (anaGram (ha _ hx) (hb _ hx)) (anaFirst (ha _ hx) (hb _ hx))
  apply generic_nonzero ho hc hd
  by_contra hn
  obtain ⟨z,hz,hw⟩ := (rank_tests ht ho hc hr.1.2.2 hr.2.1.1).2.2.mp hr.2.2
  have he : deviation a b =ᶠ[𝓝 z] fun _ => 0 := (ho.eventually_mem hz).mono (zero_on hn)
  have hs : gram a b z ⨯₃ second a b z = 0 := by
    have h₁ := Z_cross a b (anaGram (ha _ hz) (hb _ hz)) (anaFirst (ha _ hz) (hb _ hz))
    change D (tangent a b z) (deviation a b) z =
      first a b z ⨯₃ first a b z + gram a b z ⨯₃ second a b z at h₁
    rw [D_congr _ he,D_const,cross_self,zero_add] at h₁
    exact h₁.symm
  have hg : gram a b z ≠ 0 := by
    intro h
    have hg : gradient a z ⬝ᵥ gradient a z = 0 := congrFun h 0
    exact first_regular (wedge_first hw) (by rw [dotProduct_self_eq_zero.mp hg,map_zero,LinearMap.zero_apply])
  obtain ⟨s,hs⟩ := parallel hs hg
  obtain ⟨r,hr⟩ := parallel (he.eq_of_nhds) hg
  exact hw (by simp [wedge,hr,hs,cross_self])

lemma three_rows {A B C u v s t : ℝ} (ha : A ≠ 0) (hc : C ≠ 0)
    (hd : A*C - B^2 ≠ 0) (h₁ : A*s-B*u = 0) (h₂ : B*t-C*v = 0)
    (h₃ : (A+B)*(s+t)-(B+C)*(u+v) = 0) :
    ∃ d : ℝ, 2*u = d*A ∧ v+s = d*B ∧ 2*t = d*C := by
  have h₄ : A*t-C*u = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination A*C*(h₃-h₁-h₂)-B*C*h₁-B*A*h₂
  have h₅ : A*v-B*u = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hc
    linear_combination B*h₄ - A*h₂
  refine ⟨2*u/A,(div_mul_cancel₀ _ ha).symm,?_,?_⟩
  · field_simp
    linear_combination h₁+h₅
  field_simp
  linear_combination h₄

def response (X Y U V w : Point) := (X ⬝ᵥ w)*(V ⬝ᵥ w) - (Y ⬝ᵥ w)*(U ⬝ᵥ w)

lemma response_detect {X Y U V : Point} (hn : X ⨯₃ Y ≠ 0)
    (hv : (![X ⬝ᵥ X,X ⬝ᵥ Y,Y ⬝ᵥ Y] : Point) ⨯₃
      ![U ⬝ᵥ X + X ⬝ᵥ U,U ⬝ᵥ Y + X ⬝ᵥ V,V ⬝ᵥ Y + Y ⬝ᵥ V] ≠ 0) :
    ∃ w ∈ ({X,Y,X+Y} : Set Point), response X Y U V w ≠ 0 := by
  by_contra! h
  have h₁ := h X (by simp)
  have h₂ := h Y (by simp)
  have h₃ := h (X+Y) (by simp)
  simp only [response,dotProduct_add,dotProduct_comm Y X] at h₁ h₂ h₃
  have hd : (X ⬝ᵥ X)*(Y ⬝ᵥ Y) - (X ⬝ᵥ Y)^2 ≠ 0 := by
    have he := dot_ne hn
    rwa [cross_dot_cross,dotProduct_comm Y X,← pow_two] at he
  have ha : X ⬝ᵥ X ≠ 0 := dot_ne (fun h => hn (by rw [h,map_zero,LinearMap.zero_apply]))
  have hc : Y ⬝ᵥ Y ≠ 0 := dot_ne (fun h => hn (by rw [h,map_zero]))
  obtain ⟨d,h₁,h₂,h₃⟩ := three_rows ha hc hd h₁ h₂ h₃
  apply hv
  have he : (![U ⬝ᵥ X + X ⬝ᵥ U,U ⬝ᵥ Y + X ⬝ᵥ V,V ⬝ᵥ Y + Y ⬝ᵥ V] : Point) =
      d • (![X ⬝ᵥ X,X ⬝ᵥ Y,Y ⬝ᵥ Y] : Point) := by
    ext i
    fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul,
      dotProduct_comm X U,dotProduct_comm X V,dotProduct_comm Y V,← two_mul]
    · exact h₁
    · exact h₂
    exact h₃
  rw [he,map_smul,cross_self,smul_zero]

end Heat.Helmholtz.Symbol
