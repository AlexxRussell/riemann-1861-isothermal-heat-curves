module

public import Heat.Flows.TiltAnalytic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

variable {y z : Point} {t s : ℝ}

variable {A H : Labels → Point} {W : Labels → Labels} {E : Point → Point → Prop}

open FiniteHeat Reduced
variable {T : Set Point}


namespace Tilt

variable {r : ℝ} {q : Labels}

lemma chart (h : LineChart B a b A H W 0) (r : ℝ) :
    LineChart B a (label r a b) (symbol r A) (symbol r H) (rates r W) 0 := by
  refine ⟨h.dom,h.first,?_,?_,?_,?_⟩
  · exact fun y hy => ((analyticAt_const (v := r)).mul (h.first _ hy)).add (h.second _ hy)
  · intro y hy
    exact (regular_transform (left a b y) (right r (h.first _ hy) (h.second _ hy))).mpr
      ⟨units r,h.reg y hy⟩
  · intro y hy
    obtain ⟨c,hg,hd⟩ := h.image y hy
    simp only [Pi.zero_apply,smul_zero,add_zero] at hd
    refine ⟨c,?_,?_⟩
    · rw [symbol_pair,symbol_pair,change_gram r (h.first y hy) (h.second y hy),hg,
        map_add,map_smul]
    rw [rates_pair,change_drift r (h.first y hy) (h.second y hy),hd,Pi.zero_apply,
      smul_zero,add_zero]
  intro T ht ho y hy
  have he := change_ranks (units r) (fiber r a b T y)
    (fun z _ => left a b z)
    (fun z hz => right r (h.first z (ht hz.1)) (h.second z (ht hz.1)))
  exact he.1.trans (h.varies T ht ho y hy)

lemma nonzero {d : Point} (hd : d ≠ 0) :
    ∃ r : ℝ, gramAction 1 0 r 1 d 2 ≠ 0 := by
  by_contra! hz
  apply hd
  have h₀ := hz 0
  have h₁ := hz 1
  have h₂ := hz (-1)
  simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,cons_val] at h₀ h₁ h₂
  apply Quadratic.three_coords <;> simp only [Pi.zero_apply] <;> linarith

end Tilt
end Snapshot
end Heat.Flows
