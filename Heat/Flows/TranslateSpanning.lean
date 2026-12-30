module

public import Heat.Flows.TranslateSymbols
public import Heat.Flows.TranslateSolutions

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

def xSlope (P : Model) (v : Coeff 4) (s y t : ℝ) :=
  (evolve P v t) 1 + y * ((evolve P v t) 3 * deriv P.shape s)

def ySlope (P : Model) (v : Coeff 4) (s t : ℝ) :=
  (evolve P v t) 2 + (evolve P v t) 3 * P.shape s

def determinant (P : Model) (v : Coeff 4) (s y t r : ℝ) :=
  xSlope P v s y t*ySlope P v s r - ySlope P v s t*xSlope P v s y r

lemma gradient_eq (h : Chart P B a b) (hx : x ∈ B) (v : Coeff 4) (t : ℝ) :
    gradient (solution P a b v t) x =
      xSlope P v (a x) (b x) t • gradient a x + ySlope P v (a x) t • gradient b x := by
  have he := value_gradient (f := solution P a b v t) (h.first x hx) (h.second x hx)
    (l_analytic (a x) (evolve P v t)) (m_analytic P (a x) (evolve P v t))
    Filter.EventuallyEq.rfl
  rw [d_left,d_right] at he
  exact he

theorem spans_iff (h : Chart P B a b) (hc : IsConnected B) (hi : IsOpen I) (hx : x ∈ B)
    (v : Coeff 4) :
    Spanning (solution P a b v) I x ↔ ∃ t ∈ I, ∃ r ∈ I, determinant P v (a x) (b x) t r ≠ 0 := by
  have hu := solves_all h hc Six.Pencil.Fits.arc hi v
  have ch : Snapshot.Chart B a b := ⟨h.dom,fun _ hy => (h.first _ hy).contDiffAt,
    fun _ hy => (h.second _ hy).contDiffAt,h.reg⟩
  rw [ch.spanning_iff hx (fun t ht y hy => (hu.1.heat t ht y hy).1)
    (fun t ht => arcs_iff.mp (hu.2 t ht))]
  constructor
  · rintro ⟨t,ht,r,hr,he⟩
    exact ⟨t,ht,r,hr,((regular_transform (gradient_eq h hx v t) (gradient_eq h hx v r)).mp he).1⟩
  rintro ⟨t,ht,r,hr,he⟩
  exact ⟨t,ht,r,hr,(regular_transform (gradient_eq h hx v t) (gradient_eq h hx v r)).mpr
    ⟨he,h.reg _ hx⟩⟩

theorem system (h : Chart P B a b) (hc : IsConnected B) (hi : IsOpen I)
    (v : Coeff 4) (hs : ∀ x ∈ B, ∃ t ∈ I, ∃ r ∈ I, determinant P v (a x) (b x) t r ≠ 0) :
    Snapshot.System B I a b (solution P a b v) ∧
      ∀ t ∈ I, basicOnFibres a b B (solution P a b v t) := by
  have hu := solves_all h hc Six.Pencil.Fits.arc hi v
  refine ⟨⟨⟨h.dom,fun _ hy => (h.first _ hy).contDiffAt,fun _ hy => (h.second _ hy).contDiffAt,h.reg⟩,
    hc.isPreconnected,hi,hu.1,fun _ ht => arcs_iff.mp (hu.2 _ ht),fun x hx =>
      (spans_iff h hc hi hx v).mpr (hs x hx)⟩,(solves_all h hc Six.Pencil.Fits.full hi v).2⟩

end Translation
end Transnormal
end Heat.Flows
