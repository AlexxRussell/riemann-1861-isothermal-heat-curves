module

public import Heat.Helmholtz.SingularODE
public import Heat.Helmholtz.LineVariation

@[expose] public section

/-! The extraordinary singular branch gives a common plane or point label and a common angular mode for the original ordered triple. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

open Recovery (Cover ChartType)

variable {p : Point} {μ ν σ κ r s : ℝ} {a b c d e f : Scalar} {B : Set Point}
  {k : ChartType} {X Y : Model p} {M : Law}

def Family (G : Fin 3 → germs p) (μ ν σ : ℝ) :=
  ∃ m h κ r s, Angular m h κ r s ∧ ∀ i, Mode m h (G i) r s (![μ,ν,σ] i)

lemma input_basic (ho : IsOpen B) (hp : p ∈ B) (ht : Triple B a b c μ ν σ)
    (H : Cover k a b c μ ν σ p) (i : Fin 3) :
    walk H.model.field (Line.input ho hp ht i) = 0 := by
  let G := Line.input ho hp ht
  have h₀ : walk (Line.grad (G 0) ⨯₃ Line.grad (G 1)) (G i) = 0 := by
    rw [walk,dotProduct_comm]
    fin_cases i
    · exact dot_self_cross _ _
    · exact dot_cross_self _ _
    exact Line.input_rank ho hp ht
  cases k with
  | direct => exact h₀
  | swapped =>
    change walk (Line.grad (G 1) ⨯₃ Line.grad (G 0)) (G i) = 0
    rw [walk] at h₀
    rw [←cross_anticomm,walk,neg_dotProduct,h₀,neg_zero]
  | sheared =>
    change walk (Line.grad (G 0) ⨯₃ Line.grad (G 0 + G 1)) (G i) = 0
    rw [grad_add,map_add,cross_self,zero_add]
    exact h₀

theorem family (ho : IsOpen B) (hp : p ∈ B) (ht : Triple B a b c μ ν σ)
    (H : Cover k a b c μ ν σ p) (hx : singular H.model)
    (hc : IsRound H.model (corrected H.model)) : Family (Line.input ho hp ht) μ ν σ := by
  obtain ⟨m,κ,hk⟩ := panel H.system hx hc
  obtain ⟨h,r,s,hg,ha⟩ := hk.angular
  exact ⟨m,h,κ,r,s,ha,fun i => hk.mode hg ha (input_basic ho hp ht H i)
    (Line.input_wave ho hp ht i)⟩

theorem finite (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (h : Triple B a b c μ ν σ) (h' : Triple B d e f μ ν σ)
    (H : Cover k a b c μ ν σ p) (K : Cover k d e f μ ν σ p) (hx : singular H.model)
    (he : Primary H.model K.model) (hl : ¬ exceptional H.model) (hd : K.data = H.data) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B :=
  Recovery.global_of_raises h h' ho hc hp H K (Lift.raises (ordinary hx he hl) H.system K.system) hd

end Heat.Helmholtz.Singular
