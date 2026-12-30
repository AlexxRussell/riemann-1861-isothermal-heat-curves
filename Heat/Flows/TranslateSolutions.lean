module

public import Heat.Flows.TranslateEvolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {P : Model}

def solution (P : Model) (a b : Scalar) (v : Coeff 4) (t : ℝ) :=
  slice P a b (evolve P v t)

lemma flow_eq (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E)
    (hx : x ∈ B) (v : Coeff 4) (t : ℝ) :
    flow (coordinates h hc he) v t x = solution P a b v t x := by
  rw [flow,evolution_eq h hc he,field_eq,coordinates_apply,extend_mem _ hx]
  rfl

theorem solves_all (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E)
    (hi : IsOpen I) (v : Coeff 4) :
    solves B E I (solution P a b v) := by
  have hw := flow_solves (coordinates h hc he) v hi
  have hs : Snapshot.Agrees B I (solution P a b v) (flow (coordinates h hc he) v) :=
    fun t _ _ hx => (flow_eq h hc he hx _ _).symm
  refine ⟨hs.classical h.dom hi hw.1,fun t ht y hy z hz e => ?_⟩
  exact (hs _ ht hy).trans ((hw.2 t ht y hy z hz e).trans (hs _ ht hz).symm)

theorem classification (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E)
    (hi : IsOpen I) (hj : IsConnected I) :
    solves B E I u ↔ ∃! v : Coeff 4, Snapshot.Agrees B I u (solution P a b v) := by
  rw [FiniteHeat.classification (coordinates h hc he) hi hj.isPreconnected hj.nonempty]
  have heq (v : Coeff 4) : Snapshot.Agrees B I u (flow (coordinates h hc he) v) ↔
      Snapshot.Agrees B I u (solution P a b v) := by
    constructor
    · intro hu t ht x hx
      exact (hu _ ht hx).trans (flow_eq h hc he hx _ _)
    intro hu t ht x hx
    exact (hu _ ht hx).trans (flow_eq h hc he hx _ _).symm
  have eq : (fun v => Snapshot.Agrees B I u (flow (coordinates h hc he) v)) =
      (fun v => Snapshot.Agrees B I u (solution P a b v)) :=
    funext fun v => propext (heq v)
  exact iff_of_eq (congrArg ExistsUnique eq)

theorem dimension (h : Chart P B a b) (hc : IsConnected B) (he : Six.Pencil.Fits B a b E)
    (hi : IsOpen I) (hj : IsConnected I) : Dimension B I (solves B E I) 4 := by
  let e := coordinates h hc he
  let : FiniteDimensional ℝ (core h.dom E) := e.symm.finiteDimensional
  have hz : Module.finrank ℝ (core h.dom E) = 4 := by
    rw [e.finrank_eq]
    exact Module.finrank_fin_fun ℝ
  rw [← hz]
  exact FiniteHeat.dimension h.dom E hi hj.isPreconnected hj.nonempty

end Translation
end Transnormal
end Heat.Flows
