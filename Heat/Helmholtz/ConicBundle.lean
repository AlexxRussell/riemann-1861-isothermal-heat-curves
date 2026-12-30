module

public import Heat.Helmholtz.ConicGlobal
public import Heat.Helmholtz.ConicSite

@[expose] public section

/-! The fibre of the space of analytic bounded row tests at an arbitrary point. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {B : Set Point} {a b c : Scalar} {μ ν σ : ℝ}
  {ho : IsOpen B} {ht : Triple B a b c μ ν σ} {F G : Point → Row} {p : Point}

def SectionRow (ho : IsOpen B) (ht : Triple B a b c μ ν σ) (F : Point → Row) :=
  ∀ x, ∀ hx : x ∈ B, Bounded 26 (F x) ∧
    (∀ i, AnalyticCoeffs (fun y => F y i) x) ∧
    ∀ L, Tests 13 (Conic.roots (input ho hx ht)) L → L (F x) = 0

lemma SectionRow.add (hf : SectionRow ho ht F) (hg : SectionRow ho ht G) :
    SectionRow ho ht (fun y => F y + G y) := by
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hf x hx
  obtain ⟨g₁,g₂,g₃⟩ := hg x hx
  refine ⟨h₁.add g₁,fun i => (h₂ i).add (g₂ i),?_⟩
  intro L hl
  rw [map_add,h₃ L hl,g₃ L hl,zero_add]

lemma SectionRow.scale (hf : SectionRow ho ht F) (r : ℂ) :
    SectionRow ho ht (fun y => C r • F y) := by
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hf x hx
  refine ⟨h₁.scale r,fun i => (coeffs_const (C r) x).mul (h₂ i),?_⟩
  intro L hl
  dsimp only
  rw [scalar_row,map_smul,h₃ L hl,smul_zero]

def fibreRows (ho : IsOpen B) (ht : Triple B a b c μ ν σ) (p : Point) : Submodule ℂ Row where
  carrier := {W | ∃ F, SectionRow ho ht F ∧ F p = W}
  zero_mem' := by
    refine ⟨fun _ => 0,?_,rfl⟩
    intro x hx
    exact ⟨fun i => by simp,fun _ => coeffs_const _ _,fun L _ => map_zero L⟩
  add_mem' := by
    rintro _ _ ⟨F,hF,rfl⟩ ⟨G,hG,rfl⟩
    exact ⟨_,hF.add hG,rfl⟩
  smul_mem' := by
    rintro r _ ⟨F,hF,rfl⟩
    exact ⟨_,hF.scale r,scalar_row _ _⟩

lemma generator_section (ho : IsOpen B) (ht : Triple B a b c μ ν σ)
    (k : ℕ) (hk : k ≤ 6) (P : RingC) (hp : P.natDegree + 2*(k+1) ≤ 26) :
    SectionRow ho ht (fun x => P • tabulate a b c k x) := by
  intro x hx
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [tabulate_roots ho hx ht]
    exact fun i => (deg_mul (le_refl P.natDegree) (principal_degree (adj (input ho hx ht)) k i)).trans hp
  · intro i
    exact (coeffs_const P x).mul (tabulate_analytic (Reg.eigen_analytic ho ht.first _ hx)
      (Reg.eigen_analytic ho ht.second _ hx) (Reg.eigen_analytic ho ht.third _ hx) k i)
  intro L hl
  rw [tabulate_roots ho hx ht]
  exact hl k hk P hp

theorem analytic_lifts (ho : IsOpen B) (ht : Triple B a b c μ ν σ)
    (hp : p ∈ B) (hd : Decisive (input ho hp ht)) (s : Slots 26) :
    ∃ F, SectionRow ho ht F ∧ F p = mon s := by
  change mon s ∈ fibreRows ho ht p
  by_contra hn
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  apply hL
  apply hd (d := 13) le_rfl
  · intro k hk P hP
    apply hker
    exact ⟨_,generator_section ho ht k hk P hP,congrArg (P • ·) (tabulate_roots ho hp ht k)⟩
  exact fun i => (atom_degree s.1 s.2 i).trans (Nat.lt_succ_iff.mp s.2.isLt)

end Heat.Helmholtz.Conic
