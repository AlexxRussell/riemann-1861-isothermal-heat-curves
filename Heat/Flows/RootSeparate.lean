module

public import Heat.Flows.RootCoupling

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}

variable {p q ℓ m : ℝ} {α β : ℝ → ℝ}


def Smooth (I : Set ℝ) (a : ℝ → ℝ) := ∀ t ∈ I, ContDiffAt ℝ ∞ a t

lemma curve_good (ha : Smooth I α) (hb : Smooth I β) : Good J I (curve α β) := by
  constructor
  · intro t _ x _
    apply ContDiffAt.analyticAt
    unfold curve sq
    fun_prop
  intro t ht x _
  have he := ha t ht
  have hf := hb t ht
  change ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => α z.1*z.2+β z.1*z.2^2) (t,x)
  exact ((he.comp (t,x) contDiffAt_fst).mul contDiffAt_snd).add
    ((hf.comp (t,x) contDiffAt_fst).mul (contDiffAt_snd.pow 2))

variable {l : Labels → ℝ}

theorem separate (ho : IsOpen U) (hc : IsConnected U) (hi : IsOpen I) (hk : k ≠ 0)
    (hf : Good U I F) (he : Equations U I 4 d cross (base k ℓ m l) F) :
    ∃ W α β, Good (proj 0 U) I W ∧ Smooth I α ∧ Smooth I β ∧
      ∀ t ∈ I, EqOn (F t) (mixed W (curve α β) t) U := by
  have hz : ∀ t ∈ I, ∀ z ∈ U, step e₁ (step e₂ (F t)) z = 0 := by
    intro t ht z hz
    have h := (he t ht z hz).2.1
    rw [normal_steps (hf.spatial _ ht _ hz),dot₃] at h
    simp only [cross,Matrix.cons_val,mul_zero,add_zero,zero_add,mul_one] at h
    linarith
  obtain ⟨W,V,hw,hv,hg⟩ := mixed_factor ho hc hi hf hz
  have eq := (equations hw hv).mp (same_equations ho hi hg he)
  have hO := proj_open 1 ho
  have hC := proj_connected 1 hc
  obtain ⟨r,hr⟩ := hC.nonempty
  let β := fun t => deriv (deriv (V t)) r / 2
  let α := fun t => deriv (V t) r - 2*β t*r
  let γ := fun t => V t r - curve α β t r
  have h₁ := hv.dx hO hi
  have h₂ := h₁.dx hO hi
  have hb : Smooth I β := fun t ht => (h₂.time ht hr).div_const 2
  have ha : Smooth I α := fun t ht =>
    (h₁.time ht hr).sub ((contDiffAt_const.mul (hb _ ht)).mul contDiffAt_const)
  have hq : Smooth I γ := fun t ht =>
    (hv.time ht hr).sub ((curve_good ha hb).time ht hr)
  refine ⟨shift W γ,α,β,hw.add (Good.temporal hq),ha,hb,?_⟩
  intro t ht z hz
  have hpp : deriv (V t) r = slope (α t) (β t) r := by unfold slope α;ring
  have hqq : ∀ x ∈ proj 1 U, deriv (deriv (V t)) x = 2*β t := by
    intro x hx
    rw [coupling (a := errorTerm radius 4 W t) (b := errorTerm (rate ℓ m) d V t)
      (C := deriv (deriv (V t))) ho hc hk (eq t ht) hx hr]
    unfold β
    ring
  have he' := integrate_twice hO hC.isPreconnected (hv.spatial t ht) hr hpp hqq (mem_proj 1 hz)
  rw [hg t ht hz]
  unfold mixed shift γ curve
  rw [he']
  ring

end Root
end Split
end Heat.Flows
