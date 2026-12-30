module

public import Heat.Helmholtz.WideWaveCharts
public import Heat.Helmholtz.WideWaveOrdinary

@[expose] public section

/-! All constant-mode triples outside the two fixed-speed cases are recovered on a dense open set. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open ConstantMode (Pair)
open Parametric (Menu LineChart FirstOrder GeneratesGuarded Certifies)
open BiWave (Stack traceD trace_shows)
open Fibre (Shows)
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ d : ℝ}
  {P : Poly (FirstOrder Slot)} {L : Menu (state source) 18}

def display (a b : Scalar) (μ ν σ d : ℝ) : Slot → Scalar :=
  Sum.elim (fun i _ => ![μ,ν,σ,d] i)
    (Sum.elim (fun j : Stack 5 => traceD _ a j.2) (fun j : Stack 5 => traceD _ b j.2))

def create (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hp : Pair μ ν σ d (Null.atPoint ha) (Null.atPoint hb)) : Seed :=
  ⟨p,![μ,ν,σ,d],Null.atPoint ha,Null.atPoint hb,hp⟩

lemma fit (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hp : Pair μ ν σ d (Null.atPoint ha) (Null.atPoint hb)) :
    Parametric.Fits (state source) (display a b μ ν σ d) (create ha hb hp) := by
  rintro (j|w|w)
  · exact Shows.constant _
  · exact trace_shows (x:=create ha hb hp) (f:=source.left) (A:=a) ⟨ha,rfl⟩ w.2
  exact trace_shows (x:=create ha hb hp) (f:=source.right) (A:=b) ⟨hb,rfl⟩ w.2

def Recovers (P : Poly (FirstOrder Slot)) (L : Menu (state source) 18)
    (a b : Scalar) (μ ν σ d : ℝ) (o : Point) :=
  ∃ j, ∃ C ∈ L j, ∃ z v, ∃ ψ : C.Map o, C.Passes P z v ∧ C.chart.Solves z v ψ ∧
    let T := C.out ψ
    Shows a (T left) ∧ Shows b (T right) ∧ labels (evaluate o ∘ T) = ![μ,ν,σ,d]

theorem Charts.cover (h : Charts P L) (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ht : Triple B₀ a b c μ ν σ) (hr : pairRank B₀ a b = 3)
    (hz : ∀ x ∈ B₀, c x = d) (hf : ¬ Fixed B₀ a b) :
    Generic B₀ (Recovers P L a b μ ν σ d) := by
  obtain ⟨U,hU,hu,hx⟩ := h.2 (display a b μ ν σ d)
  have hw := (ConstantMode.generic_wedge ho hc ht hr).and (generic ho hc ht hr hf)
  refine ((BiWave.generic_of_dense ho hU hu).and hw).imp ?_
  rintro x hB ⟨hm,hw',hg⟩
  have ha := Reg.eigen_analytic ho ht.first x hB
  have hb := Reg.eigen_analytic ho ht.second x hB
  have hP := ConstantMode.of_global ho ht hr hz hB hw' ha hb
  let q := create ha hb hP
  obtain ⟨j,C,hC,z,v,ψ,hg',hψ,he⟩ := hx q hm (fit ha hb hP) (hg ha hb)
  refine ⟨j,C,hC,z,v,ψ,hg',hψ,?_⟩
  change Shows a (C.out (o:=q.center) ψ left) ∧ Shows b (C.out ψ right) ∧
    labels (evaluate q.center ∘ C.out ψ) = ![μ,ν,σ,d]
  rw [he]
  exact ⟨⟨ha,rfl⟩,⟨hb,rfl⟩,rfl⟩

end WideWave

end Heat.Helmholtz.Rational
