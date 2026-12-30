module

public import Heat.Helmholtz.RationalCollection

@[expose] public section

/-! Every probe of the spatial third derivatives lies in the same real homogeneous symbol used for global uniqueness. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

abbrev ThirdIndex := Bool × Fin 3 × Fin 3 × Fin 3

def third (X : Collection p) : ThirdIndex → Batch p :=
  fun (b,i,j,k) => d i (d j (d k (if b then X.b else X.a)))

def view (v : ThirdIndex → ℝ) (b : Bool) : Cube := fun i j k => v (b,i,j,k)

lemma Visible.first_probe (h : Visible s n X) (x : Ω) (v : ThirdIndex → ℝ) :
    Cubic s (third X) x v X.a (view v false) :=
  ⟨h.left,h.lapA h.left h.right,fun i j k => Lead.variable (u:=third X) (v:=v) (false,i,j,k)⟩

lemma Visible.last_probe (h : Visible s n X) (x : Ω) (v : ThirdIndex → ℝ) :
    Cubic s (third X) x v X.b (view v true) :=
  ⟨h.right,h.lapB h.left h.right,fun i j k => Lead.variable (u:=third X) (v:=v) (true,i,j,k)⟩

lemma Visible.kernel (h : Visible s 3 X) {v : ThirdIndex → ℝ}
    (hv : Probe (readAt p) s (third X) x v) :
    Recovery.Kernel (X.model x) (view v false) (view v true) := by
  have ha := h.first_probe x v
  have hb := h.last_probe x v
  exact ⟨ha.harmonic hv,hb.harmonic hv,
    square_rows hv ha hb (h.label X.chartC h.C) (h.label X.chartU h.U) X.square,
    mixed_rows hv ha hb (h.label X.chartD h.D) (h.label X.chartV h.V) X.mixed⟩

lemma jet3_of_top (h : Jet s 2 f)
    (ht : ∀ i j k, Known (readAt p) s (d i (d j (d k f)))) : Jet s 3 f :=
  ⟨h.base,fun k => ⟨(h.lower k).base,fun j => ⟨((h.lower k).lower j).base,fun i => ht i j k⟩⟩⟩

theorem Visible.third [Finite I] (h : Visible s 3 X)
    (hi : ∀ x, Recovery.Injective (X.model x)) : Jet s 3 X.a ∧ Jet s 3 X.b := by
  have ht : ∀ i, Known (readAt p) s (Rational.third X i) := by
    apply reconstruct
    intro x v hv
    obtain ⟨ha,hb⟩ := hi x _ _ (h.kernel hv)
    funext ⟨b,i,j,k⟩
    cases b
    · exact congrFun (congrFun (congrFun ha i) j) k
    exact congrFun (congrFun (congrFun hb i) j) k
  exact ⟨jet3_of_top h.left (fun i j k => ht (false,i,j,k)),
    jet3_of_top h.right (fun i j k => ht (true,i,j,k))⟩

end Heat.Helmholtz.Rational
