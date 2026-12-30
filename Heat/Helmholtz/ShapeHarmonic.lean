module

public import Heat.Helmholtz.ShapeSign

@[expose] public section

/-! The harmonic branch is a real unit coordinate plus a holomorphic function of a transverse complex null coordinate. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

open Flows.Hol (coords harmonicAt gradC)
open Bivariate (step)

variable {q : Labels} {j : ℂ → ℂ} {w₀ : ℂ} {R : Labels → ℝ} {σ : ℝ}

open Recovery (pull pull_at table table_at table_tracks binary)

variable {x y : Scalar} {d : ℂ → ℂ}

def LinearLabel (p : Point) (D : Vec3 ℂ) := fixedV p D ⬝ᵥ spatial p

def HarmonicNormal (u : Q p) :=
  ∃ (A : Point) (D : Vec3 ℂ) (ε : Q p),
    A ⬝ᵥ A = 1 ∧ D ≠ 0 ∧ D ⬝ᵥ D = 0 ∧ vec A ⬝ᵥ D = 0 ∧ (ε = 1 ∨ ε = -1) ∧
    ∃ x y, ∃ h : Chart (LinearLabel p D) x y, ∃ j : ℂ → ℂ,
    ∃ hj : AnalyticAt ℂ j (coords (pair x y p)),
      u = ε*LinearLabel p (vec A) + h.lift hj

lemma label_coordinate (p : Point) (D : Vec3 ℂ) (hn : D ≠ 0) (hd : D ⬝ᵥ D = 0) :
    ComplexCoordinate (LinearLabel p D) := by
  rw [ComplexCoordinate,LinearLabel,constant_line,value_fixed,fixed_dot,hd,map_zero]
  exact ⟨rfl,hn⟩

lemma label_axis (p : Point) (D : Vec3 ℂ) {f : Q p} (hf : f = 1 ∨ f = -1) :
    G (f * LinearLabel p D) = f • fixedV p D := by
  have hh : G f = 0 := by
    rcases hf with rfl|rfl
    · exact G_one
    rw [G_neg,G_one,neg_zero]
  rw [G_mul,hh,smul_zero,zero_add,LinearLabel,constant_line]

theorem Regular.harmonic (h : Regular u) (hd : delta u = 0) : HarmonicNormal u := by
  obtain ⟨D,hn,hD,ht⟩ := h.flat_fixed hd
  obtain ⟨A,hA,ha⟩ := real_axis D hn hD
  have hh : fixedV p (vec A) ⬝ᵥ fixedV p (vec A) = 1 := by
    rw [fixed_dot,Roots.vec_dot,hA,Complex.ofReal_one,map_one]
  obtain ⟨ε,t,hε,he⟩ := unit_split h.potential.1 (L:=fixedV p D)
    (by rw [fixed_dot,hD,map_zero]) (by rw [value_fixed];exact hn) hh
    (by rw [fixed_dot,ha,map_zero]) ht
  have hv := label_coordinate p D hn hD
  obtain ⟨x,y,hx⟩ := hv.chart
  have hm : G (u-ε*LinearLabel p (vec A)) = t • G (LinearLabel p D) := by
    rw [G_sub,label_axis _ _ hε,he,add_sub_cancel_left,LinearLabel,constant_line]
  obtain ⟨j,hj,hJ⟩ := hx.holomorphic hv hm
  exact ⟨A,D,ε,hA,hn,hD,ha,hε,x,y,hx,j,hj,by rw [hJ,add_sub_cancel]⟩

lemma HarmonicNormal.equations (h : HarmonicNormal u) :
    G u ⬝ᵥ G u = 1 ∧ delta u = 0 := by
  obtain ⟨A,D,ε,hA,_,hD,ha,hε,x,y,hx,j,hj,he⟩ := h
  have hg : G u = ε • fixedV p (vec A) + hx.lift hj.deriv • fixedV p D := by
    rw [he,G_add,label_axis _ _ hε,hx.chain]
    rw [show G (LinearLabel p D) = fixedV p D from constant_line D]
  have hs : fixedV p D ⬝ᵥ fixedV p D = 0 := by rw [fixed_dot,hD,map_zero]
  have h₁ : fixedV p (vec A) ⬝ᵥ fixedV p (vec A) = 1 := by
    rw [fixed_dot,Roots.vec_dot,hA,Complex.ofReal_one,map_one]
  have h₂ : fixedV p (vec A) ⬝ᵥ fixedV p D = 0 := by rw [fixed_dot,ha,map_zero]
  constructor
  · rw [hg]
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      dotProduct_comm (fixedV p D) (fixedV p (vec A)),hs,h₁,h₂]
    rcases hε with rfl|rfl <;> ring
  have h₃ : G ε = 0 := by
    rcases hε with rfl|rfl
    · exact G_one
    rw [G_neg,G_one,neg_zero]
  rw [delta,hg,divg_add,divg_smul,divg_smul,divg_fixed,divg_fixed,along,h₃,
    along,hx.chain,show G (LinearLabel p D) = fixedV p D from constant_line D,dotProduct_smul,hs]
  simp

end Heat.Helmholtz.Elliptic
