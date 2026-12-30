module

public import Heat.Helmholtz.CubicResidue

@[expose] public section

/-! At either complex stationary point two independent rows survive.
Their Cramer determinant therefore clears both unknowns without
vanishing at the stationary point. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {p q s : ℂ} {u g v h : ℂ → ℂ}

lemma System.independent (e : System (-(s^2)) p q u g v h)
    (hs : s ≠ 0) (hp : p ≠ s) (hp' : p ≠ -s) (hq : q ≠ s) (hq' : q ≠ -s) :
    ∃ y, (∀ᶠ x in 𝓝 p, eqn (-(s^2)) x y (u x) (g x) (v y) (h y) = 0) ∧
      aa (-(s^2)) s q * bb (-(s^2)) y (h y) s -
        bb (-(s^2)) q (h q) s * aa (-(s^2)) s y ≠ 0 := by
  let k := bb (-(s^2)) q (h q) s / aa (-(s^2)) s q
  by_contra! hz
  apply forbidden_residue (c:=k) hs hp hp' e.hv e.dv e.flip.rows.self_of_nhds
  have he := critical_ne hs hq hq'
  have hn : ∀ᶠ y in 𝓝 q, y ≠ -s := isOpen_compl_singleton.eventually_mem hq'
  filter_upwards [e.rows,hn] with y hy hy'
  have h' := hz y hy
  have h1 : bb (-(s^2)) y (h y) s - k * aa (-(s^2)) s y = 0 := by
    apply (mul_eq_zero.mp (show aa (-(s^2)) s q * _ = 0 from ?_)).resolve_left he
    unfold k
    rw [mul_sub,← mul_assoc, mul_div_cancel₀ _ he]
    exact h'
  rw [critical_row] at h1
  have ha : s*(s+y) ≠ 0 := mul_ne_zero hs (by rw [add_comm]; exact fun e => hy' (eq_neg_of_add_eq_zero_left e))
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ha)).symm

def Clears (p s : ℂ) (u g : ℂ → ℂ) : Prop :=
  ∃ d U G : ℂ → ℂ, d s ≠ 0 ∧
    (∀ x, AnalyticAt ℂ d x) ∧ (∀ x, AnalyticAt ℂ U x) ∧ (∀ x, AnalyticAt ℂ G x) ∧
    (∀ᶠ x in 𝓝 p, U x = d x*u x ∧ G x = d x*g x)

lemma System.clear (e : System (-(s^2)) p q u g v h)
    (hs : s ≠ 0) (hp : p ≠ s) (hp' : p ≠ -s) (hq : q ≠ s) (hq' : q ≠ -s) :
    Clears p s u g := by
  obtain ⟨y,hy,hn⟩ := e.independent hs hp hp' hq hq'
  let a := fun x => aa (-(s^2)) x q
  let d := fun x => aa (-(s^2)) x y
  let b := bb (-(s^2)) q (h q)
  let j := bb (-(s^2)) y (h y)
  let c := rr (-(s^2)) q (v q) (h q)
  let f := rr (-(s^2)) y (v y) (h y)
  refine ⟨fun x => a x*j x-b x*d x,fun x => c x*j x-b x*f x,fun x => a x*f x-c x*d x,
    hn,?_,?_,?_,?_⟩
  · intro x
    unfold a b d j bb aa cc dd
    fun_prop
  · intro x
    unfold b c j f bb rr aa cc dd
    fun_prop
  · intro x
    unfold a c d f rr aa dd
    fun_prop
  filter_upwards [e.rows.self_of_nhds,hy] with x hx hx'
  exact cramer_data (to_row hx) (to_row hx')

lemma Clears.evaluate (e : Clears p s u g) :
    ∃ U G : ℂ, ∀ c y v h : ℂ, (∀ᶠ x in 𝓝 p, eqn c x y (u x) (g x) v h = 0) →
      eqn c s y U G v h = 0 := by
  obtain ⟨d,U,G,hn,hd,hu,hg,he⟩ := e
  refine ⟨U s/d s,G s/d s,?_⟩
  intro c y v h hr
  let F := fun x => aa c x y * U x + bb c y h x * G x - rr c y v h x * d x
  have hf : AnalyticOnNhd ℂ F univ := by
    intro x _
    unfold F bb rr aa cc dd
    fun_prop
  have hz : F =ᶠ[𝓝 p] 0 := by
    filter_upwards [hr,he] with x hx hx'
    unfold F
    rw [hx'.1,hx'.2,← to_row hx]
    simp only [Pi.zero_apply]
    ring
  have hs := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ _) hz (mem_univ s)
  change F s = 0 at hs
  unfold F bb rr at hs
  unfold eqn
  field_simp
  linear_combination hs

end Heat.Helmholtz.Hol.Cube
