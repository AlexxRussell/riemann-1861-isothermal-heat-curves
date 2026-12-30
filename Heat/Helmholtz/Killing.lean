module

public import Heat.Helmholtz.Calculus

@[expose] public section

/-! Restrictions on all continuous Euclidean symmetries of the triple. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b c : Scalar} {B : Set Point} {p d w : Point} {μ₁ μ₂ μ₃ : ℝ}

def motion (d w x : Point) := d + (w ⨯₃ x)

def Kills (B : Set Point) (d w : Point) (f : Scalar) : Prop :=
  ∀ x ∈ B, motion d w x ⬝ᵥ gradient f x = 0

def Symmetry (B : Set Point) (a b c : Scalar) : Prop :=
  ∃ d w : Point, (d ≠ 0 ∨ w ≠ 0) ∧ Kills B d w a ∧ Kills B d w b ∧ Kills B d w c

lemma anaMotion (d w p : Point) : AnalyticAt ℝ (motion d w) p :=
  anaAdd analyticAt_const (anaCross analyticAt_const analyticAt_id)

lemma D_motion (u d w x : Point) : D u (motion d w) x = w ⨯₃ u := by
  have hw : AnalyticAt ℝ (fun _ : Point => w) x := analyticAt_const
  have hd : AnalyticAt ℝ (fun _ : Point => d) x := analyticAt_const
  have hi : AnalyticAt ℝ (fun x : Point => x) x := analyticAt_id
  unfold motion
  rw [D_add u hd (anaCross hw hi), D_cross u hw hi, D_id, D_const, D_const]
  simp

lemma Kills.transport (hk : Kills B d w a) (ho : IsOpen B) (hp : p ∈ B)
    (ha : AnalyticAt ℝ a p) : D (motion d w p) (gradient a) p = w ⨯₃ gradient a p := by
  have hz : (fun x => motion d w x ⬝ᵥ gradient a x) =ᶠ[𝓝 p] (fun _ => 0) :=
    (ho.eventually_mem hp).mono hk
  apply dotProduct_eq
  intro u
  have he := D_congr u hz
  rw [D_dot u (anaMotion d w p) (anaGrad ha), D_const,D_motion,
    dotProduct_comm (motion d w p),D_grad_symm _ _ ha,skew_dot w u] at he
  linarith

lemma Kills.no_zero (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hn : d ≠ 0 ∨ w ≠ 0) (ha : Kills B d w a) (hb : Kills B d w b) (hc : Kills B d w c) :
    ∀ x ∈ B, motion d w x ≠ 0 := by
  intro x hx he
  have hw : w ≠ 0 := by
    intro hh
    have hd : d = 0 := by simpa [motion,hh] using he
    exact hn.elim (fun h => h hd) (fun h => h hh)
  have aux {f : Scalar} {μ : ℝ} (hf : EigenOn B f μ) (hk : Kills B d w f) :
      ∃ r : ℝ, gradient f x = r • w := by
    have hh := hk.transport ho hx (Reg.eigen_analytic ho hf x hx)
    rw [he,show D 0 (gradient f) x = 0 from map_zero _] at hh
    exact parallel hh.symm hw
  obtain ⟨r,hr⟩ := aux h.first ha
  obtain ⟨s,hs⟩ := aux h.second hb
  obtain ⟨t,ht⟩ := aux h.third hc
  have hf := one_regular (h.rank x hx)
  simp [regular,hr,hs,ht] at hf

lemma Kills.gram (ha : Kills B d w a) (hb : Kills B d w b) (ho : IsOpen B)
    (hp : p ∈ B) (h₁ : AnalyticAt ℝ a p) (h₂ : AnalyticAt ℝ b p) :
    D (motion d w p) (gram a b) p = 0 := by
  let u := motion d w p
  have hd := anaGram h₁ h₂
  have aux {f g : Scalar} (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
      (he : Kills B d w f) (he' : Kills B d w g) :
      D u (fun y => gradient f y ⬝ᵥ gradient g y) p = 0 := by
    rw [D_dot u (anaGrad hf) (anaGrad hg), he.transport ho hp hf, he'.transport ho hp hg,
      skew_dot w (gradient f p), dotProduct_comm (gradient f p),neg_add_cancel]
  funext i
  rw [← D_coord _ hd i]
  fin_cases i
  · exact aux h₁ h₁ ha ha
  · exact aux h₁ h₂ ha hb
  · exact aux h₂ h₂ hb hb

theorem Symmetry.first_zero (hs : Symmetry B a b c) (h : Triple B a b c μ₁ μ₂ μ₃)
    (ho : IsOpen B) : ∀ p ∈ B, first a b p = 0 := by
  obtain ⟨d,w,hn,ha,hb,hc⟩ := hs
  intro p hp
  have hm := Kills.no_zero h ho hn ha hb hc p hp
  have hz : motion d w p ⨯₃ tangent a b p = 0 := by
    unfold tangent
    rw [cross_cross_eq_smul_sub_smul',hb p hp,dotProduct_comm,ha p hp,
      zero_smul,zero_smul,sub_zero]
  obtain ⟨r,hr⟩ := parallel hz hm
  have hh := ha.gram hb ho hp (Reg.eigen_analytic ho h.first p hp)
    (Reg.eigen_analytic ho h.second p hp)
  change D (tangent a b p) (gram a b) p = 0
  rw [hr, D_vec_smul, hh, smul_zero]

theorem Symmetry.rank_one (hs : Symmetry B a b c) (h : Triple B a b c μ₁ μ₂ μ₃)
    (ho : IsOpen B) : genericRank B a b c = 1 := by
  have swap {a b c : Scalar} (h : Symmetry B a b c) : Symmetry B b c a := by
    obtain ⟨d,w,hn,ha,hb,hc⟩ := h
    exact ⟨d,w,hn,hb,hc,ha⟩
  rw [genericRank,pair_one_iff.mpr (hs.first_zero h ho),
    pair_one_iff.mpr ((swap hs).first_zero (rotateTriple h) ho),
    pair_one_iff.mpr ((swap (swap hs)).first_zero (rotateTriple (rotateTriple h)) ho)]
  decide

end Heat.Helmholtz
