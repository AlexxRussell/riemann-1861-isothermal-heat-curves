module

public import Heat.Helmholtz.ReducedCompare

@[expose] public section

/-! Recover the geometric stamp and four profile marks directly from the 87-coordinate vector. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}
variable {A B C : Scalar} {μ ν σ : ℝ} {k : ChartType} {b : Kind} {l : Fin 4}
  {P : Recovery.Cover k A B C μ ν σ o}

def decodeSecond (t : Index → ℝ) (x : Bool) : Recovery.Second :=
  ⟨base t x,Realize.first t x,fun j => t (.inr (.inl (x,.inr (.inr j))))⟩

def decodeStamp (t : Index → ℝ) : Recovery.Stamp :=
  let table (i : Fin 4) (j : Indices) := t (.inr (.inr (.inl (i,j))))
  ⟨decodeSecond t false,decodeSecond t true,table 0,table 1,table 2,table 3⟩

lemma decode_stamp (P : Recovery.Cover k A B C μ ν σ o) :
    decodeStamp (values (record P)) = P.model.stamp := rfl

lemma decode_profile (P : Recovery.Cover k A B C μ ν σ o) :
    modeAt (values (record P)) = P.profile := by
  let h := P.ordinary.submersion
  let F := Recovery.table h P.analytic
  rw [Recovery.Patch.profile,←P.ordinary.pencil.datum_eq σ P.analytic]
  funext i
  fin_cases i
  · exact Recovery.table_value h P.analytic 0 0
  · exact Recovery.table_value h P.analytic 1 0
  · exact Recovery.table_value h P.analytic 0 1
  change evaluate o (2 * P.model.D 0 0 * F 2 0 - P.model.C 0 0 * F 1 1) =
    Fiber.Order.evaluate _ (2 * _ * _ - _ * _)
  simp only [F,map_sub,map_mul,map_ofNat,Recovery.offset0,Recovery.offset1,Recovery.table_value]
  rfl

lemma same_data {D E G : Scalar} (Q : Recovery.Cover k D E G μ ν σ o)
    (hp : Occurs k A B C o b) (hq : Occurs k D E G o b)
    (he : values (record Q) ∘ keep b = values (record P) ∘ keep b) :
    Q.data = P.data := by
  have hv := compare ((flag_iff Q b).mpr hq) ((flag_iff P b).mpr hp) he
  rw [Recovery.Patch.data,Recovery.Patch.data,←decode_stamp,←decode_stamp,←decode_profile,
    ←decode_profile,hv]

end Reduced

end Heat.Helmholtz.Rational
