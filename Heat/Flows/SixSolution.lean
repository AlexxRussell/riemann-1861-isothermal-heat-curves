module

public import Heat.Flows.SixTransport

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}

variable {B : Set Point} {a b u : Scalar} {x : Point}

variable {E : Point → Point → Prop} {I : Set ℝ} {t : ℝ} {w : ℝ → Scalar}
open Snapshot


lemma nilpotent_slice (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    (he : Fits B a b E) (hu : stable B E u) :
    EqOn (laplacian^[4] u) 0 B := by
  have hm : view B u ∈ core h.dom E := ⟨u,hu,rfl⟩
  rw [← m.range hr h hc he] at hm
  obtain ⟨v,hv⟩ := hm
  have e (n : ℕ) : EqOn (laplacian^[n] u) (laplacian^[n] (m.poly v ∘ pair a b)) B := by
    induction n with
    | zero => exact fun y hy => (congrFun hv ⟨y,hy⟩).symm
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact fun _ hy => lap_congr (ih.eventuallyEq_of_mem (h.dom.mem_nhds hy))
  exact (e 4).trans (m.polyharmonic hr h v)

def temperature (a b : Scalar) (t : ℝ) (v : Coeff 6) :=
  advance t (m.poly v ∘ pair a b)

lemma from_slice (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    (he : Fits B a b E) (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I)
    (hw : solves B E I w) : Agrees B I w (advance t (w t)) :=
  transport h.dom hi hj ht hw (fun _ hs =>
    m.nilpotent_slice hr h hc he (hw.slice h.dom hi hs))

lemma existence (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    (he : Fits B a b E) (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I) (v : Coeff 6) :
    solves B E I (m.temperature a b t v) := by
  let e := m.coordinates hr h hc he
  let z := evolve (matrix e) v (-t)
  have hw := flow_solves e z hi
  have hz : evolve (matrix e) z t = v := by
    simpa only [neg_neg] using FiniteHeat.inverse (matrix e) v (-t)
  have hy : EqOn (flow e z t) (m.poly v ∘ pair a b) B := by
    intro x hx
    rw [flow,hz,field_at e v ⟨x,hx⟩]
    rfl
  have ha := m.from_slice hr h hc he hi hj ht hw
  have hb : Agrees B I (m.temperature a b t v) (flow e z) :=
    fun s hs => (advance_congr h.dom hy t s).symm.trans (ha s hs).symm
  exact ⟨hb.classical h.dom hi hw.1,fun s hs x hx y hy hxy =>
    (hb s hs hx).trans ((hw.2 s hs x hx y hy hxy).trans (hb s hs hy).symm)⟩

/-- Formula (7) in physical variables. At any chosen time the free
coefficients are those of the global polynomial in the two labels. -/
theorem solution (hr : m.regular) (h : m.Chart B a b) (hc : IsConnected B)
    (he : Fits B a b E) (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I) :
    solves B E I w ↔ ∃! v : Coeff 6, Agrees B I w (m.temperature a b t v) := by
  constructor
  · intro hw
    have hm : view B (w t) ∈ core h.dom E := ⟨_,hw.slice h.dom hi ht,rfl⟩
    rw [←m.range hr h hc he] at hm
    obtain ⟨v,hv⟩ := hm
    have hy : EqOn (w t) (m.poly v ∘ pair a b) B :=
      fun y hy => (congrFun hv ⟨y,hy⟩).symm
    have ha := m.from_slice hr h hc he hi hj ht hw
    refine ⟨v,fun s hs => (ha s hs).trans (advance_congr h.dom hy t s),?_⟩
    intro z hz
    obtain ⟨x,hx⟩ := hc.nonempty
    apply m.injective hr h.dom hx (h.first _ hx) (h.second _ hx) (h.reg _ hx)
    funext y
    have hu := hz t ht y.property
    rw [temperature,advance_start] at hu
    exact hu.symm.trans (hy y.property)
  rintro ⟨v,hv,_⟩
  have hw := m.existence hr h hc he hi hj ht v
  exact ⟨hv.classical h.dom hi hw.1,fun s hs x hx y hy hxy =>
    (hv s hs hx).trans ((hw.2 s hs x hx y hy hxy).trans (hv s hs hy).symm)⟩

end Pencil
end Six
end Heat.Flows
