module

public import Heat.Helmholtz.InverseSpace

@[expose] public section

/-! At most two real parameters in each new order above twelve for invertible graphs. Outside the balance condition the entire Helmholtz triple is uniquely determined. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open Bivariate (step step_analytic step_second)
variable {p : Point} {a b c : Scalar} {F : Labels → ℝ}
  {B : Set Point} {μ ν σ : ℝ} {G : Fin 3 → germs p}


variable {d e f : Scalar} {n : ℕ}

def Ordinary (G : Fin 3 → germs p) := ∃ s : Sheet G, Valid s

lemma actual_chosen (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (hu : Triple B d e f μ ν σ) (hn : 12 ≤ n) (hj : Agree n a b c d e f p)
    (hs : Ordinary (input ho hx ht)) (hv : Ordinary (input ho hx hu)) (z : ℂ) :
    project p (n+1) (input ho hx hu) - project p (n+1) (input ho hx ht) ∈
      chosen n z (input ho hx ht) := by
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,hv⟩ := hv
  obtain ⟨hh,he⟩ := comparison ho hx ht hu hn hj
  refine ⟨actual ho hx ht hu hn hj,?_⟩
  rw [←map_sub]
  exact hs.atlas_reads hv hn hh he z

def Two (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    (s : Sheet (input ho hx ht)) :=
  ∃ z : ℂ, ∀ n ≥ 12,
    let M := chosen n z (input ho hx ht)
    let D := project p (n+1)
    FiniteDimensional ℝ M ∧ Module.finrank ℝ M ≤ 2 ∧
    (OffBalance s → M = ⊥) ∧
    (∀ d e f, ∀ hu : Triple B d e f μ ν σ, Ordinary (input ho hx hu) →
      Agree n a b c d e f p → D (input ho hx hu) - D (input ho hx ht) ∈ M) ∧
    ∀ d e f d' e' f', ∀ hu : Triple B d e f μ ν σ, ∀ hv : Triple B d' e' f' μ ν σ,
      Agree n a b c d e f p → Agree n a b c d' e' f' p →
      (D (input ho hx hv) = D (input ho hx hu) ↔ Agree (n+1) d e f d' e' f' p)

theorem Valid.two (ho : IsOpen B) (hx : p ∈ B) (ht : Triple B a b c μ ν σ)
    {s : Sheet (input ho hx ht)} (hs : Valid s) : Two ho hx ht s := by
  obtain ⟨z,hz⟩ := (eventually_eval_ne_zero_cofinite hs.leading_ne).exists
  refine ⟨z,?_⟩
  intro n hn
  obtain ⟨hf,hd,hq⟩ := hs.bound hz hn
  refine ⟨hf,hd,hq,fun _ _ _ hu hv hj => actual_chosen ho hx ht hu hn hj ⟨s,hs⟩ hv z,?_⟩
  intro d e f d' e' f' hu hv hj hk
  apply separates ho hx hu hv
  rw [agree_iff ho hx hu hv]
  have h₁ := (agree_iff ho hx ht hu).mp hj
  have h₂ := (agree_iff ho hx ht hv).mp hk
  intro i
  simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using (vanish p n).sub_mem (h₂ i) (h₁ i)

theorem unique (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b c μ ν σ) (hu : Triple B d e f μ ν σ)
    {s : Sheet (input ho hx ht)} (hs : Valid s) (hv : Ordinary (input ho hx hu))
    (hn : OffBalance s) (hj : Agree 12 a b c d e f p) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B := by
  obtain ⟨z,hz⟩ := hs.two ho hx ht
  have hh (k : ℕ) : Agree (12+k) a b c d e f p := by
    induction k with
    | zero => exact hj
    | succ k ih =>
      obtain ⟨_,_,h₀,h₁,_⟩ := hz (12+k) (by omega)
      have he := h₁ d e f hu hv ih
      rw [h₀ hn,Submodule.mem_bot,sub_eq_zero] at he
      exact (separates ho hx ht hu ih).mp he
  have hl (n : ℕ) : Agree (n+3) a b c d e f p := by
    apply (agree_iff ho hx ht hu).mpr
    intro i
    exact restrict ((agree_iff ho hx ht hu).mp (hh n) i) (by omega)
  exact ⟨continue_jet (Reg.eigen_analytic ho ht.first) (Reg.eigen_analytic ho hu.first)
      hc hx (fun n => (hl n).1),
    continue_jet (Reg.eigen_analytic ho ht.second) (Reg.eigen_analytic ho hu.second)
      hc hx (fun n => (hl n).2.1),
    continue_jet (Reg.eigen_analytic ho ht.third) (Reg.eigen_analytic ho hu.third)
      hc hx (fun n => (hl n).2.2)⟩

theorem residual_valid (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν σ) (hr : RankCase B a b c 3) (F : Labels → ℝ) :
    ∀ᶠ p in _root_.residual Point, ∀ hx : p ∈ B,
      AnalyticAt ℝ F (pair a b p) → c =ᶠ[𝓝 p] F ∘ pair a b →
      Null.detH F (pair a b p) ≠ 0 →
      ∃ s : Sheet (input ho hx ht), Valid s ∧ s.det = Null.detH F (pair a b p) ∧
        Two ho hx ht s := by
  obtain ⟨U,hu,_,hd,he⟩ := Symbol.deviation_nonzero ho hc ht hr
  filter_upwards [ready a b F,inside Uᶜ] with p hp hs hx hf hg hi
  have hh : p ∈ U := by
    by_contra hn
    have hz := hs hn
    rw [hu.isClosed_compl.closure_eq] at hz
    obtain ⟨y,hy,hw⟩ := mem_closure_iff_nhds.mp (hd hx) _ hz
    exact hy hw
  obtain ⟨s,hs,hm⟩ := valid_graph ho hx ht (he _ hh) hf hg hi hp
  exact ⟨s,hs,hm,hs.two ho hx ht⟩

theorem residual_unique (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν σ) (hr : RankCase B a b c 3)
    (hu : Triple B d e f μ ν σ) (hr' : RankCase B d e f 3) (F R : Labels → ℝ) :
    ∀ᶠ p in _root_.residual Point, p ∈ B →
      AnalyticAt ℝ F (pair a b p) → c =ᶠ[𝓝 p] F ∘ pair a b →
      0 < Null.detH F (pair a b p) →
      AnalyticAt ℝ R (pair d e p) → f =ᶠ[𝓝 p] R ∘ pair d e →
      Null.detH R (pair d e p) ≠ 0 →
      Agree 12 a b c d e f p → EqOn d a B ∧ EqOn e b B ∧ EqOn f c B := by
  filter_upwards [residual_valid ho hc ht hr F,residual_valid ho hc hu hr' R]
    with p hp hy hx hf hg hi hf' hg' hi' hj
  obtain ⟨s,hs,he,_⟩ := hp hx hf hg hi.ne'
  obtain ⟨t,hv,_,_⟩ := hy hx hf' hg' hi'
  exact unique ho hc hx ht hu hs ⟨t,hv⟩ (off_of_positive (by rwa [he])) hj

end Heat.Helmholtz.Invertible
