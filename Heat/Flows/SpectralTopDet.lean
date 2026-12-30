module

public import Heat.Flows.SpectralScale
public import Heat.Flows.SpectralWeights

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {f g : P} {a b : ℝ} {m n j : ℕ}


def wt : Fin 4 → ℕ := ![0,1,1,2]

lemma total_wt : ∑ i, wt i = 4 := by rw [Fin.sum_univ_four];rfl

def Leading (v : Vec) (n : ℕ) (y : RealRow) := ∀ j, High (v j) (wt j) n (y j)

def padded (A : PolyTable) := Matrix.of fun i j => pad (wt j) (A i j)

lemma det_pad (A : PolyTable) : (padded A).det = pad 4 A.det := by
  let φ : P →+* P := compRingHom (X^2)
  have he : padded A = Matrix.of fun i j => X^(wt j) * φ.mapMatrix A i j := by
    apply Matrix.ext
    intro i j
    exact mul_comm _ _
  rw [he,det_mul_row,← RingHom.map_det,Finset.prod_pow_eq_pow_sum,total_wt,mul_comm]
  rfl

lemma top_det {A : PolyTable} {m : Fin 4 → ℕ} {M : RealTable}
    (h : ∀ i j, Top (A i j) (m i) (M i j)) :
    Top A.det (∑ i, m i) M.det := by
  rw [det_apply,det_apply]
  apply Top.sum
  intro σ
  have he := Top.prod Finset.univ (fun i => h (σ i) i)
  rw [Equiv.sum_comp σ m] at he
  exact he.sign _

lemma high_det {A : PolyTable} {m : Fin 4 → ℕ} {M : RealTable}
    (h : ∀ i, Leading (A i) (m i) (M i)) :
    High A.det 4 (∑ i, m i) M.det := by
  unfold High
  rw [← det_pad]
  exact top_det (fun i j => h i j)

end Spectral
end Heat.Flows
