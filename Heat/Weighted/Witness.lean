module

public import Heat.Weighted.Counterexample

@[expose] public section

/-! Joint analyticity and recovery of the full label fibres from temperatures. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {B : Set Point} {p q : Point} {I : Set ℝ} {n : ℕ}

lemma analytic_r (hp : p ∈ upper) : ContDiffAt ℝ ⊤ r p := by
  have hy : 0 < p 1 := hp
  exact (show ContDiffAt ℝ ⊤ (fun x : Point => x 0 ^ 2 + x 1 ^ 2) p by fun_prop).sqrt
    (by positivity)

lemma analytic_H (hp : p ∈ upper) : ContDiffAt ℝ ⊤ H p := by
  have hx : ContDiffAt ℝ ⊤ X p := by unfold X; fun_prop
  exact (((analytic_r hp).add hx).sqrt (rx_pos hp).ne').div (analytic_r hp) (r_pos hp).ne'

lemma analytic_s (hp : p ∈ upper) : ContDiffAt ℝ ⊤ s p :=
  (analytic_r hp).add (show ContDiffAt ℝ ⊤ Z p by unfold Z; fun_prop)

lemma analytic_Q (hp : p ∈ upper) : ContDiffAt ℝ ⊤ Q p :=
  (analytic_H hp).mul (analytic_s hp)

theorem signal_analytic (n : ℕ) :
    AnalyticOnNhd ℝ (fun x : ℝ × Point => signal n x.1 x.2) (univ ×ˢ upper) := by
  rintro ⟨t,p⟩ ⟨_,hp⟩
  have hh : ContDiffAt ℝ ⊤ (fun x : ℝ × Point => H x.2) (t,p) :=
    (analytic_H hp).comp (t,p) (by fun_prop : ContDiffAt ℝ ⊤ Prod.snd (t,p))
  have hs : ContDiffAt ℝ ⊤ (fun x : ℝ × Point => s x.2) (t,p) :=
    (analytic_s hp).comp (t,p) (by fun_prop : ContDiffAt ℝ ⊤ Prod.snd (t,p))
  apply ContDiffAt.analyticAt
  simp only [signal,heat,add_zero,packet,one_mul]
  refine hh.mul (ContDiffAt.sum (s := Finset.univ)
    (f := fun (i : Fin n) (x : ℝ × Point) => exp (freq i * s x.2) * exp (rate i*x.1)) ?_)
  intro i _
  exact ((contDiffAt_const.mul hs).exp).mul (by fun_prop)

def readout (F : Profile) (c : ℝ) (t : ℝ) (q : Labels) := q 0 * F t (q 1 / q 0) + c

theorem global_label (hp : p ∈ upper) (F : Profile) (c t : ℝ) :
    heat F c t p = readout F c t (pair H Q p) := by
  simp only [heat,readout,pair,Matrix.cons_val,Q,mul_div_cancel_left₀ _ (H_pos hp).ne']

theorem signal_labels (hp : p ∈ upper) (hq : q ∈ upper)
    (ho : IsOpen I) (hi : I.Nonempty) (hm : 3 ≤ n) :
    (∀ t ∈ I, signal n t p = signal n t q) ↔ pair H Q p = pair H Q q := by
  constructor
  · intro h
    have he (t : ℝ) (ht : t ∈ I) :
        ∑ i : Fin n, (shape i p-shape i q) * exp (rate i*t) = 0 * exp (0*t) := by
      simp only [sub_mul,Finset.sum_sub_distrib,← signal_eq,h t ht,sub_self,zero_mul]
    obtain ⟨i,j,hij,_,_⟩ := two_survive hm 0
    obtain ⟨hH,hs⟩ := labels_of_shape hp hq hij
      (sub_eq_zero.mp (exp_unique_ne ho hi he i (rate_pos _).ne'))
      (sub_eq_zero.mp (exp_unique_ne ho hi he j (rate_pos _).ne'))
    simp only [pair,Q,hH,hs]
  · intro e t _
    rw [signal,global_label hp,global_label hq,e]

theorem ball_in_upper {a : Point} {R : ℝ} (h : R ≤ a 1) : ball a R ⊆ upper := by
  intro x hx
  have hR : 0 < R := hx.1
  change 0 < x 1
  by_contra! h'
  have he : R ≤ a 1 - x 1 := by linarith
  have hsq : R^2 ≤ (a 1-x 1)^2 := pow_le_pow_left₀ hR.le he 2
  have hx' : (x 0-a 0)^2 + (x 1-a 1)^2 + (x 2-a 2)^2 < R^2 := hx.2
  linarith only [hx',hsq,sq_nonneg (x 0-a 0),sq_nonneg (x 2-a 2)]

theorem ball_counterexample {a : Point} {R : ℝ} (hr : 0 < R) (ha : R ≤ a 1)
    (hi : IsOpen I) (hn : I.Nonempty) :
    let B := ball a R
    (∀ x ∈ B, regular H Q x ∧ laplacian H x = 0 ∧ laplacian Q x = 0 ∧
      arcRank H Q B x = 3 ∧ globalRank H Q B x = 3) ∧
    CaloricOn B I (signal 4) ∧
    (∀ t ∈ I, basicOnArcs H Q B (signal 4 t)) ∧
    (∀ x ∈ B, Spanning (signal 4) I x) ∧
    ¬ ParallelEnvelope (signal 4) B I ∧ ¬ ThreeProducts (signal 4) B I :=
  counterexample (open_ball a R) ⟨a,mem_ball hr⟩ (ball_in_upper ha) hi hn

end Heat.Weighted
