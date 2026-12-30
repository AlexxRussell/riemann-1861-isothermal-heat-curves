module

public import Heat.Flows.TrackHessian

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection


namespace Jet
open Reduced
variable {M N : Law}

variable {L : Pair (Poly p)} {u : Track p}

def Profile (M N : Law) (u : Track p) :=
  ∀ j, (M.coeff p).transverse (u j) = 0 ∧ u (j+1) = (N.coeff p).op (u j)

lemma Profile.jet (h : Profile M N u) : HeatJet (germ M N p) u := by
  constructor
  · simp only [germ,op_C,op_X]
    exact funext fun j => (h j).2.symm
  simp only [germ,op_C]
  exact funext fun j => (h j).1

def data (M N : Law) (u : Track p) (i : Fin 4) :=
  sample p (pack (germ M N p) u i)

lemma Profile.relations_le (h : Profile M N u) (hr : Regular M N p) :
    relations M N p ≤ kernel (data M N u) := by
  have ht := hr.represents
  obtain ⟨hx,hy⟩ := complete (H := (germ M N p).hess) (k := (germ M N p).k)
    (by rw [Pair.det];exact hr.good) (h.jet.horizontal hr.good) (h.jet.vertical hr.good)
  exact kills ht.horizontal ht.vertical hx hy

lemma slot_apply (z : Four (Stream ℝ)) (i : Fin 4) : contract (slot i) z = z i := unit _ _

lemma slot_scale (z : Four (Stream ℝ)) (r : ℝ) (i : Fin 4) :
    contract (r • slot i) z = r • z i := by
  have hh : Polynomial.C r • slot i = r • slot i :=
    IsScalarTower.algebraMap_smul P r (slot i)
  rw [← hh,scale,op_C,slot_apply]

def firstAt (u : Track p) (j : ℕ) := evaluate p (Bivariate.X (u j))
def secondAt (u : Track p) (j : ℕ) := evaluate p (Bivariate.Y (u j))

lemma Profile.linear (h : Profile M N u) (hr : Regular M N p) {a b : ℝ}
    (hl : a • slot 1 + b • slot 2 ∈ relations M N p) :
    a * firstAt u 0 + b * secondAt u 0 = 0 := by
  have he : contract (a • slot 1 + b • slot 2) (data M N u) = 0 :=
    h.relations_le hr hl
  rw [add,slot_scale,slot_scale] at he
  exact congrFun he 0

lemma Profile.scalar (h : Profile M N u) (hr : Regular M N p) {c : ℝ}
    (hx : (Polynomial.X : P) • slot 1 - c • slot 1 ∈ relations M N p)
    (hy : (Polynomial.X : P) • slot 2 - c • slot 2 ∈ relations M N p) :
    firstAt u 1 = c * firstAt u 0 ∧ secondAt u 1 = c * secondAt u 0 := by
  have he (i : Fin 4) (hh : (Polynomial.X : P) • slot i - c • slot i ∈ relations M N p) :
      data M N u i 1 = c * data M N u i 0 := by
    have hk : contract ((Polynomial.X : P) • slot i - c • slot i) (data M N u) = 0 :=
      h.relations_le hr hh
    rw [sub,slot_scale,scale,slot_apply,op_X,sub_eq_zero] at hk
    exact congrFun hk 0
  exact ⟨he 1 hx,he 2 hy⟩

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
