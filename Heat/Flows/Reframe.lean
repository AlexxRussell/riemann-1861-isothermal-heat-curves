module

public import Heat.Flows.Angles

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic
namespace Form

def mixForm (f g : Form) (a b : ℝ) : Form where
  A := a • f.A + b • g.A
  l := a • f.l + b • g.l
  c := a * f.c + b * g.c
  symm := by rw [IsSymm,transpose_add,transpose_smul,transpose_smul,f.symm.eq,g.symm.eq]

lemma mix_value (f g : Form) (a b : ℝ) (x : Point) :
    (f.mixForm g a b).value x = a * f.value x + b * g.value x := by
  simp only [mixForm,value,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,add_dotProduct,
    smul_dotProduct,smul_eq_mul]
  ring

def moved (f : Form) (R : Motion) : Form where
  A := R.Oᵀ * f.A * R.O
  l := R.Oᵀ *ᵥ f.U R.t
  c := f.value R.t
  symm := by rw [IsSymm,transpose_mul,transpose_mul,transpose_transpose,f.symm.eq,Matrix.mul_assoc]

lemma moved_value (f : Form) (R : Motion) (x : Point) :
    (f.moved R).value x = f.value (R.act x) := by
  have lin : (R.Oᵀ *ᵥ f.U R.t) ⬝ᵥ x = f.U R.t ⬝ᵥ R.O *ᵥ x := by
    rw [dotProduct_comm,dotProduct_transpose_mulVec]
  have quad : x ⬝ᵥ (R.Oᵀ * f.A * R.O) *ᵥ x =
      R.O *ᵥ x ⬝ᵥ f.A *ᵥ (R.O *ᵥ x) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,dotProduct_comm]
  simp only [value,moved,quad,lin]
  simp only [Motion.act,U,add_dotProduct,mulVec_add,dotProduct_add]
  rw [f.symm.dotProduct_mulVec_comm (x := R.t) (y := R.O *ᵥ x),dotProduct_comm (f.A *ᵥ R.t)]
  ring

open Axis

lemma as_poly (f : Form) (x : Point) :
    poly (f.A 0 0) (f.A 0 1) (f.A 0 2) (f.A 1 2) (f.A 1 1) (f.A 2 2)
      (f.l 0) (f.l 1) (f.l 2) x = f.value x - f.c := by
  have sym (i j : Fin 3) : f.A j i = f.A i j := congrFun (congrFun f.symm.eq i) j
  simp only [poly,value,dot₃,mulVec]
  rw [sym 0 1,sym 0 2,sym 1 2]
  ring

lemma coord (f g : Form) (R : Motion) :
    ∃ a b c d e h u v w : ℝ, Move f.value g.value (f.moved R).value
      (poly a b c d e h u v w) := by
  let h := g.moved R
  refine ⟨h.A 0 0,h.A 0 1,h.A 0 2,h.A 1 2,h.A 1 1,h.A 2 2,h.l 0,h.l 1,h.l 2,
    .mk R 1 0 0 0 1 (-(g.moved R).c) (by norm_num)
    (by simp [moved_value]) (fun x => ?_)⟩
  simpa only [moved_value,zero_mul,zero_add,one_mul,sub_eq_add_neg] using (g.moved R).as_poly x

end Form
end Quadratic

end Heat.Flows
