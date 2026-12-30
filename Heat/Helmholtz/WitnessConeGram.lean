module

public import Heat.Helmholtz.WitnessConeODE
public import Heat.Helmholtz.ConeSharp

@[expose] public section

/-! Geometry of the circular distance-squared label q = (r - c)^2 + z^2
paired with the harmonic cone weight H on the upper half-space. For c ≠ 0
and z ≠ 0, r parametrizes fibres locally and the Gram variation has rank 3. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace DistanceCone

open Heat.Weighted

def q (c : ℝ) (p : Point) : ℝ := (r p - c) ^ 2 + p 2 ^ 2

def dVec : Point := ![1, 0, 0]
def eVec (c : ℝ) (p : Point) : Point := ![0, 2 * H p * c, 0]
def kVec (c : ℝ) (p : Point) : Point := ![0, -H p, 4 * q c p]

lemma q_nonneg (c : ℝ) (p : Point) : 0 ≤ q c p := by
  unfold q
  positivity

lemma q_pos (c : ℝ) {p : Point} (hz : p 2 ≠ 0) : 0 < q c p := by
  unfold q
  positivity

lemma analytic_r {p : Point} (hp : p ∈ upper) : AnalyticAt ℝ r p := by
  have h0 : AnalyticAt ℝ (fun x : Point => x 0 ^ 2 + x 1 ^ 2) p :=
    ((anaCoord analyticAt_id 0).pow 2).add ((anaCoord analyticAt_id 1).pow 2)
  have hne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
    have : 0 < p 1 := hp
    positivity
  exact (h0.contDiffAt.sqrt hne).analyticAt

lemma analytic_H {p : Point} (hp : p ∈ upper) : AnalyticAt ℝ H p :=
  Reg.eigen_analytic upper_open (Fiber.Cone.eig_H Subset.rfl) p hp

lemma analytic_q (c : ℝ) {p : Point} (hp : p ∈ upper) : AnalyticAt ℝ (q c) p :=
  (((analytic_r hp).sub analyticAt_const).pow 2).add ((anaCoord analyticAt_id 2).pow 2)

lemma smooth_q (c : ℝ) {p : Point} (hp : p ∈ upper) : ContDiffAt ℝ 2 (q c) p :=
  (((smooth_r hp).sub contDiffAt_const).pow 2).add ((smooth_Z p).pow 2)

lemma grad_q (c : ℝ) {p : Point} (hp : p ∈ upper) :
    gradient (q c) p = (2 * (r p - c)) • gradient r p + (2 * p 2) • gradient Weighted.Z p := by
  have hr : ContDiffAt ℝ 2 (fun x => r x + -c) p := (smooth_r hp).add contDiffAt_const
  have hz : ContDiffAt ℝ 2 Weighted.Z p := smooth_Z p
  have he : q c = fun x => (r x + -c) ^ 2 + Weighted.Z x ^ 2 := by
    funext x; unfold q Weighted.Z; ring
  have hgc : gradient (fun _ : Point => -c) p = 0 := by funext j; simp [gradient, coordinate]
  rw [he, grad_add (hr.pow 2 |>.differentiableAt (by decide))
    (hz.pow 2 |>.differentiableAt (by decide))]
  funext i
  change coordinate i (fun x => (r x + -c) ^ 2) p +
    coordinate i (fun x => Weighted.Z x ^ 2) p = _
  rw [coord_square hr i, coord_square hz i]
  change 2 * (r p - c) * gradient (fun x => r x + -c) p i +
    2 * Weighted.Z p * gradient Weighted.Z p i = _
  rw [grad_add (smooth_r hp |>.differentiableAt (by decide)) (differentiableAt_const (-c)),
    hgc, add_zero]
  simp [Weighted.Z]

lemma norm_q (c : ℝ) {p : Point} (hp : p ∈ upper) :
    gradient (q c) p ⬝ᵥ gradient (q c) p = 4 * q c p := by
  have hn := norm_r hp
  rw [grad_r hp, dot₃] at hn
  rw [grad_q c hp, grad_r hp, z_grad, dot₃]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, q] at *
  linear_combination 4 * (r p - c) ^ 2 * hn

lemma Hq (c : ℝ) {p : Point} (hp : p ∈ upper) :
    gradient H p ⬝ᵥ gradient (q c) p = H p * (c / r p - 1) := by
  rw [grad_q c hp, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, rH hp, z_grad, dot₃, vertical_H hp]
  have hr := (r_pos hp).ne'
  simp only [Matrix.cons_val, mul_zero, zero_mul, add_zero]
  field_simp
  ring

lemma lap_q (c : ℝ) {p : Point} (hp : p ∈ upper) :
    laplacian (q c) p = 6 - 2 * c / r p := by
  have hr : ContDiffAt ℝ 2 (fun x => r x + -c) p := (smooth_r hp).add contDiffAt_const
  have hrc : laplacian (fun x => r x + -c) p = 1 / r p := by
    rw [Weighted.lap_add (smooth_r hp) contDiffAt_const, lap_r hp]
    simp [laplacian, coordinate]
  have hgr : gradient (fun x => r x + -c) p = gradient r p := by
    rw [grad_add ((smooth_r hp).differentiableAt (by decide)) (differentiableAt_const (-c))]
    funext j; simp [gradient, coordinate]
  have he : q c = fun x => (r x + -c) ^ 2 + Weighted.Z x ^ 2 := by
    funext x; unfold q Weighted.Z; ring
  rw [he, Weighted.lap_add (hr.pow 2) ((smooth_Z p).pow 2), lap_square hr, lap_square (smooth_Z p),
    hrc, hgr, norm_r hp, lap_Z, z_grad, dot₃]
  have hpos := (r_pos hp).ne'
  simp only [Matrix.cons_val, sub_eq_add_neg]
  field_simp
  ring

lemma radius_det_q (c : ℝ) {p : Point} (hp : p ∈ upper) :
    gradient r p ⬝ᵥ (gradient H p ⨯₃ gradient (q c) p) =
      2 * p 2 * (gradient r p ⬝ᵥ (gradient H p ⨯₃ gradient s p)) := by
  rw [grad_q c hp, grad_s hp, grad_r hp, z_grad, dot₃, cross_apply]
  rw [dot₃, cross_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
  ring

lemma radius_det_q_ne (c : ℝ) {p : Point} (hp : p ∈ upper) (hz : p 2 ≠ 0) :
    gradient r p ⬝ᵥ (gradient H p ⨯₃ gradient (q c) p) ≠ 0 := by
  rw [radius_det_q c hp]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hz) (radius_det hp)

lemma regular_Hq (c : ℝ) {p : Point} (hp : p ∈ upper) (hz : p 2 ≠ 0) :
    regular H (q c) p := by
  intro he
  apply radius_det_q_ne c hp hz
  rw [he, dotProduct_zero]

lemma gram_Hq (c : ℝ) {p : Point} (hp : p ∈ upper) :
    Flows.gram H (q c) p =
      (1 / (2 * r p ^ 3)) • dVec + (1 / (2 * r p)) • eVec c p + kVec c p := by
  rw [Flows.gram, norm_H hp, Hq c hp, norm_q c hp]
  have hr := (r_pos hp).ne'
  funext i
  fin_cases i
  · simp [dVec, eVec, kVec]
  · simp [dVec, eVec, kVec]; field_simp; ring
  · simp [dVec, eVec, kVec]

lemma along_Hq {c : ℝ} {B : Set Point} (hB : B ⊆ upper) {p y : Point}
    (hy : y ∈ fibre H (q c) B p) (v : Point) :
    v ⬝ᵥ Flows.gram H (q c) y =
      1 / (2 * r y ^ 3) * (v ⬝ᵥ dVec) +
      1 / (2 * r y) * (v ⬝ᵥ eVec c p) + v ⬝ᵥ kVec c p := by
  rw [gram_Hq c (hB hy.1), dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  simp only [eVec, kVec, hy.2.1, hy.2.2]

lemma variation_ne_Hq {c : ℝ} (hc : c ≠ 0) {p : Point} (hp : p ∈ upper) :
    dVec ⨯₃ eVec c p ≠ 0 := by
  intro he
  have h := congrFun he 2
  rw [cross_apply] at h
  simp [dVec, eVec] at h
  exact h.elim (H_pos hp).ne' hc

lemma normals_Hq {c : ℝ} {B : Set Point} (ho : IsOpen B) (hB : B ⊆ upper)
    {p : Point} (hp : p ∈ B) (hz : p 2 ≠ 0) {v : Point}
    (h : ∀ y ∈ connectedComponentIn (fibre H (q c) B p) p,
      v ⬝ᵥ Flows.gram H (q c) y = v ⬝ᵥ Flows.gram H (q c) p) :
    v ⬝ᵥ dVec = 0 ∧ v ⬝ᵥ eVec c p = 0 := by
  have hu := hB hp
  obtain ⟨γ, _, _, hγ⟩ := local_parameter ho hp (smooth_H hu) (smooth_q c hu) (smooth_r hu)
    (radius_det_q_ne c hu hz)
  have he : ∀ᶠ t in 𝓝 (r p),
      1 / (2 * t ^ 3) * (v ⬝ᵥ dVec) + 1 / (2 * t) * (v ⬝ᵥ eVec c p) +
        (v ⬝ᵥ kVec c p - v ⬝ᵥ Flows.gram H (q c) p) = 0 := by
    filter_upwards [hγ] with t ht
    have hf := h _ ht.1
    rw [along_Hq hB (connectedComponentIn_subset _ _ ht.1), ht.2] at hf
    linear_combination hf
  obtain ⟨hd, he', _⟩ := reciprocal_unique (r_pos hu) he
  exact ⟨hd, he'⟩

theorem rank_Hq {c : ℝ} (hc : c ≠ 0) {B : Set Point} (ho : IsOpen B) (hB : B ⊆ upper)
    {p : Point} (hp : p ∈ B) (hz : p 2 ≠ 0) :
    arcRank H (q c) B p = 3 ∧ globalRank H (q c) B p = 3 := by
  have h₁ : 3 ≤ arcRank H (q c) B p :=
    three_le_of_normals (mem_connectedComponentIn (self_mem_fibre hp H (q c)))
      (variation_ne_Hq hc (hB hp)) (fun _ h => normals_Hq ho hB hp hz h)
  have h₂ : globalRank H (q c) B p ≤ 3 := by
    let v : Point := ![0, 0, 1]
    have hn : v ≠ 0 := fun he => one_ne_zero (show (1 : ℝ) = 0 from congrFun he 2)
    have hd : v ⬝ᵥ dVec = 0 := by rw [dot₃]; simp [v, dVec]
    have he : v ⬝ᵥ eVec c p = 0 := by rw [dot₃]; simp [v, eVec]
    apply rankOn_le_three (self_mem_fibre hp H (q c)) hn
    intro y hy
    rw [along_Hq hB hy, along_Hq hB (self_mem_fibre hp H (q c)), hd, he]
    ring
  have := arcRank_le_globalRank H (q c) B p
  omega

end DistanceCone

end Heat.Helmholtz.Witness
