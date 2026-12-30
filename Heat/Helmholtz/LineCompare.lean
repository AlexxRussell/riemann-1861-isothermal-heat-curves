module

public import Heat.Helmholtz.LineFourth

@[expose] public section

/-! The line comparison theorem for two genuine Helmholtz triples. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber

variable {p u v t : Point} {q μ ν ρ r : ℝ} {n : ℕ} {a b c d e f m l : Scalar}
  {B : Set Point}

def Agree (n : ℕ) (a b c d e f : Scalar) (p : Point) :=
  Jet n d a p ∧ Jet n e b p ∧ Jet n f c p

theorem compare_at (h : Scaled u v t q) (ho : IsOpen B) (hx : ray p t r ∈ B)
    (hg : Chart a b c m l u v (ray p t r))
    (ht : Triple B a b c μ ν ρ) (hs : Triple B d e f μ ν ρ)
    (hj : ∀ᶠ s in 𝓝 r, Agree (n+3) a b c d e f (ray p t s)) :
    Agree (n+4) a b c d e f (ray p t r) := by
  have ha := Reg.eigen_analytic ho ht.first _ hx
  have hb := Reg.eigen_analytic ho ht.second _ hx
  have hc := Reg.eigen_analytic ho ht.third _ hx
  have hd := Reg.eigen_analytic ho hs.first _ hx
  have he := Reg.eigen_analytic ho hs.second _ hx
  have hf := Reg.eigen_analytic ho hs.third _ hx
  have hx₁ := (data_of hs.first ho hx hd).sub (data_of ht.first ho hx ha)
  have hx₂ := (data_of hs.second ho hx he).sub (data_of ht.second ho hx hb)
  have hx₃ := (data_of hs.third ho hx hf).sub (data_of ht.third ho hx hc)
  have h₀ := hj.self_of_nhds
  have hy := juxtapose hx₁ hx₂ hx₃
    ((jet_iff hd ha).mp h₀.1) ((jet_iff he hb).mp h₀.2.1) ((jet_iff hf hc).mp h₀.2.2)
    (contact hd ha (hj.mono fun _ h => h.1))
    (contact he hb (hj.mono fun _ h => h.2.1))
    (contact hf hc (hj.mono fun _ h => h.2.2))
  have hr := rank_zero hd he hf ((ho.eventually_mem hx).mono hs.rank)
  obtain ⟨h₁,h₂,h₃⟩ := order_step h (hg.pull ha hb hc) hr (hg.along_ne ha hb) hg.symb hy
  exact ⟨(jet_iff hd ha).mpr h₁,(jet_iff he hb).mpr h₂,(jet_iff hf hc).mpr h₃⟩

theorem prolong_line (h : Scaled u v t q) (ho : IsOpen B) (hx : p ∈ B)
    (hg : Chart a b c m l u v p)
    (ht : Triple B a b c μ ν ρ) (hs : Triple B d e f μ ν ρ)
    (hj : ∀ᶠ s in 𝓝 (0:ℝ), Agree 3 a b c d e f (ray p t s)) (n : ℕ) :
    ∀ᶠ s in 𝓝 (0:ℝ), Agree (n+3) a b c d e f (ray p t s) := by
  induction n with
  | zero => exact hj
  | succ n ih =>
    have ha := Reg.eigen_analytic ho ht.first _ hx
    have hb := Reg.eigen_analytic ho ht.second _ hx
    have hy : Tendsto (ray p t) (𝓝 0) (𝓝 p) := by
      simpa using (ray_derivative p t 0).continuousAt.tendsto
    filter_upwards [hy.eventually (ho.eventually_mem hx),hy.eventually (hg.near ha hb),
      eventually_eventually_nhds.mpr ih] with r hr hg he
    rw [show n.succ+3 = n+4 by omega]
    exact compare_at h ho hr hg ht hs he

end Heat.Helmholtz.Line
