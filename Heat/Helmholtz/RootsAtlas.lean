module

public import Heat.Helmholtz.RootsLift
public import Heat.Helmholtz.SingularExplicit

@[expose] public section

/-! An open dense choice of points supporting both the one-root and two-root tests. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

open Singular (Stable Ground Smooth Coherent)
open Recovery (Cover ChartType)

variable {μ ν σ : ℝ} {a b c d e f : Scalar} {B : Set Point} {k : ChartType}

def Ordinary (X : Model p) := Singular.Ordinary X ∧ Stable (tilt X)

lemma ground {P : Point → Prop} {F : ∀ p, P p → Model p} (h : Smooth F) :
    Ground P fun p hp => Ordinary (F p hp) := by
  have ha := h.left.hess h.field h.right.grad
  have hb := h.right.hess h.field h.right.grad
  have ht : Coherent (P:=P) fun _ _ => 2 := by
    simpa only [map_ofNat] using Coherent.const P 2
  have hm : Coherent (P:=P) fun p hp => tilt (F p hp) := by
    simp only [tilt,sq]
    exact ((ha.mul ha).sub (((ht.mul h.cross).mul ha).mul hb)).add (h.diag.mul (hb.mul hb))
  exact h.ordinary.and hm.stable

abbrev HasSeed := Singular.Meets (@Ordinary)

theorem atlas (ho : IsOpen B) (hc : IsPreconnected B) (ht : Triple B a b c μ ν σ)
    (hr : pairRank B a b = 2) : Generic B (HasSeed a b c μ ν σ) :=
  Singular.atlas_of_ground (@Ordinary) (fun a b C E => ground (Singular.smooth a b C E))
    ho hc ht hr

def Determined (B : Set Point) (H : Cover k a b c μ ν σ p) :=
  ∀ d e f, Triple B d e f μ ν σ → ∀ K : Cover k d e f μ ν σ p, Ordinary K.model →
    K.data = H.data → EqOn d a B ∧ EqOn e b B ∧ EqOn f c B

theorem finite (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (ht : Triple B a b c μ ν σ) (H : Cover k a b c μ ν σ p) (hr : Ordinary H.model)
    (hd : evaluate p (Singular.det H.model) ≠ 0) (he : ¬ Resonance H.model) :
    Determined B H := by
  intro d e f ht' K hk hh
  have hne : coeff H.model.U 0 0 ≠ pivot H.model ^ 2 := by
    rw [Singular.det,map_sub,map_pow,sub_ne_zero] at hd
    exact hd
  exact Recovery.global_of_raises ht ht' ho hc hp H K
    (Singular.Lift.raises (lift (congrArg Prod.fst hh) hne hr.2 hk.2 he) H.system K.system) hh

theorem alternatives (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (ht : Triple B a b c μ ν σ) (H : Cover k a b c μ ν σ p) (hr : Ordinary H.model) :
    (Singular.singular H.model ∧ Singular.Profiles (Line.input ho hp ht) μ ν σ) ∨
    (0 < evaluate p (Singular.det H.model) ∧ Resonance H.model) ∨ Determined B H := by
  by_cases hd : evaluate p (Singular.det H.model) = 0
  · obtain ⟨hn,hf|hf⟩ := Singular.alternatives ho hc hp ht H hr.1 hd
    · exact Or.inl ⟨hn,Singular.profiles_iff.mp hf⟩
    exact Or.inr (.inr (fun d e f h K k => hf d e f h K k.1))
  right
  by_cases he : Resonance H.model
  · left
    refine ⟨?_,he⟩
    rw [Singular.det,map_sub,map_pow,sub_pos]
    exact he.positive H.system
  exact Or.inr (finite ho hc hp ht H hr hd he)

theorem hyperbolic (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (ht : Triple B a b c μ ν σ) (H : Cover k a b c μ ν σ p) (hr : Ordinary H.model)
    (hd : evaluate p (Singular.det H.model) < 0) : Determined B H := by
  apply finite ho hc hp ht H hr hd.ne
  intro he
  rw [Singular.det,map_sub,map_pow,sub_neg] at hd
  exact (he.positive H.system).not_ge hd.le

end Heat.Helmholtz.Roots
