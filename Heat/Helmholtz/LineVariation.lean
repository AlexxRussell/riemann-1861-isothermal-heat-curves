module

public import Heat.Helmholtz.LineDimension

@[expose] public section

/-! Every difference over a fixed third jet belongs to the homogeneous fourth-order space. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p u v : Point} {μ ν ρ : ℝ} {a b c d e f m l : Scalar} {B : Set Point} {n : ℕ}

def input (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ) : Fin 3 → germs p :=
  ![Null.atPoint (Reg.eigen_analytic ho ht.first _ hx),
    Null.atPoint (Reg.eigen_analytic ho ht.second _ hx),
    Null.atPoint (Reg.eigen_analytic ho ht.third _ hx)]

def matrix (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ) (hg : Chart a b c m l u v p) :=
  tensor (row (Null.atPoint hg.left) (Null.atPoint hg.right))
    (grad (input ho hx ht 0) ⨯₃ grad (input ho hx ht 1))

lemma input_wave (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ) :
    ∀ i, Eigen (![μ,ν,ρ] i) (input ho hx ht i) := by
  intro i
  fin_cases i
  · exact data_of ht.first ho hx (Reg.eigen_analytic ho ht.first _ hx)
  · exact data_of ht.second ho hx (Reg.eigen_analytic ho ht.second _ hx)
  exact data_of ht.third ho hx (Reg.eigen_analytic ho ht.third _ hx)

lemma agree_iff (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ)
    (hs : Triple B d e f μ ν ρ) :
    Agree n a b c d e f p ↔ ∀ i, (input ho hx hs - input ho hx ht) i ∈ vanish p n := by
  have ha := jet_iff (n := n) (Reg.eigen_analytic ho hs.first _ hx)
    (Reg.eigen_analytic ho ht.first _ hx)
  have hb := jet_iff (n := n) (Reg.eigen_analytic ho hs.second _ hx)
    (Reg.eigen_analytic ho ht.second _ hx)
  have hc := jet_iff (n := n) (Reg.eigen_analytic ho hs.third _ hx)
    (Reg.eigen_analytic ho ht.third _ hx)
  rw [Agree,ha,hb,hc]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩ i
    fin_cases i
    · exact h₁
    · exact h₂
    exact h₃
  exact fun h => ⟨h 0,h 1,h 2⟩

lemma input_rank (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ) :
    grad (input ho hx ht 2) ⬝ᵥ (grad (input ho hx ht 0) ⨯₃ grad (input ho hx ht 1)) = 0 :=
  rank_zero (Reg.eigen_analytic ho ht.first _ hx) (Reg.eigen_analytic ho ht.second _ hx)
    (Reg.eigen_analytic ho ht.third _ hx) ((ho.eventually_mem hx).mono ht.rank)

lemma linearized (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ)
    (hs : Triple B d e f μ ν ρ) (hg : Chart a b c m l u v p)
    (hj : Agree 3 a b c d e f p) :
    E₀ (matrix ho hx ht hg) (input ho hx hs - input ho hx ht) ∈ vanish p 5 := by
  have he := hg.pull (Reg.eigen_analytic ho ht.first _ hx) (Reg.eigen_analytic ho ht.second _ hx)
    (Reg.eigen_analytic ho ht.third _ hx)
  have h := (agree_iff ho hx ht hs).mp hj
  rw [matrix,E₀,linearization]
  simp only [Pi.sub_apply,grad_sub]
  exact taylor (n := 0) (grad_small (h 0)) (grad_small (h 1)) (grad_small (h 2))
    he (input_rank ho hx hs)

theorem variation (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν ρ)
    (hs : Triple B d e f μ ν ρ) (hg : Chart a b c m l u v p)
    (hj : Agree 3 a b c d e f p) :
    input ho hx hs - input ho hx ht ∈ admissible (matrix ho hx ht hg) := by
  have h₀ := linearized ho hx ht hs hg hj
  have hy := (agree_iff ho hx ht hs).mp hj
  have he (i : Fin 3) : Eigen (![μ,ν,ρ] i) ((input ho hx hs - input ho hx ht) i) :=
    (input_wave ho hx hs i).sub (input_wave ho hx ht i)
  obtain ⟨h₁,h₂⟩ := prolong_terms (n := 0) (A := matrix ho hx ht hg)
    (expand_eigen he) (expand_order hy) h₀
  exact mem_admissible.mpr ⟨⟨fun i => (he i).trace (hy i),hy⟩,down (down h₀),h₁,h₂⟩

end Heat.Helmholtz.Line
