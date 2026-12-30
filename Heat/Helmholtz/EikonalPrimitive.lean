module

public import Heat.Helmholtz.EikonalHarmonic

@[expose] public section

/-! The real and imaginary parts of a closed divergence-free analytic germ both have analytic potentials. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Umbilic (Vec)
open Line (pack)

variable {p : Point} {f : Scalar} {A : Point → Point} {U : Vec p}

lemma sym_pack (ha : AnalyticAt ℝ A p)
    (hs : ∀ i j, Line.grad (pack ha j) i = Line.grad (pack ha i) j) :
    ∀ᶠ x in 𝓝 p, symmetric A x := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have he := (Null.eq_iff (anaD (anaCoord ha j) (axis i))
    (anaD (anaCoord ha i) (axis j))).mp (hs i j)
  filter_upwards [ha.eventually_analyticAt,he] with y hy he
  rw [← D_coord _ hy,← D_coord _ hy]
  exact he

lemma trace_pack (ha : AnalyticAt ℝ A p)
    (ht : ∑ i, Line.grad (pack ha i) i = 0) : ∀ᶠ x in 𝓝 p, traceless A x := by
  let H (i : Fin 3) := anaD (anaCoord ha i) (axis i)
  rw [Fin.sum_univ_three] at ht
  have he := (Null.zero_iff (((H 0).add (H 1)).add (H 2))).mp ht
  filter_upwards [ha.eventually_analyticAt,he] with y hy he
  rw [traceless,← D_coord _ hy,← D_coord _ hy,← D_coord _ hy]
  exact he

theorem real_primitive (hs : ∀ i j, Line.grad (U j) i = Line.grad (U i) j)
    (ht : ∑ i, Line.grad (U i) i = 0) : ∃ f : germs p, Line.grad f = U := by
  obtain ⟨A,ha,rfl⟩ := Umbilic.unpack U
  obtain ⟨f,hf,he⟩ := local_primitive ha (sym_pack ha hs) (trace_pack ha ht)
  refine ⟨Null.atPoint hf,?_⟩
  rw [Line.grad_at]
  funext i
  exact (Null.eq_iff _ _).mpr (he.mono fun _ h => congrFun h i)

theorem primitive {N : V p} (hc : Closed N) (hd : divg N = 0) : ∃ s : Q p, G s = N := by
  have he (i j) : G (N j) i = G (N i) j := by
    have hh := hc (base p i) (base p j)
    rw [dotProduct_comm _ (base p j),dotProduct_comm _ (base p i),base_dot,base_dot,
      base_move,base_move] at hh
    exact hh
  have hr := congrArg QuadraticAlgebra.re hd
  have hi := congrArg QuadraticAlgebra.im hd
  simp only [divg,Fin.sum_univ_three,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    G_re,G_im,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero] at hr hi
  obtain ⟨f,hf⟩ := real_primitive (U:=fun j => (N j).re)
    (fun i j => congrArg QuadraticAlgebra.re (he i j)) (by rw [Fin.sum_univ_three]; exact hr)
  obtain ⟨g,hg⟩ := real_primitive (U:=fun j => (N j).im)
    (fun i j => congrArg QuadraticAlgebra.im (he i j)) (by rw [Fin.sum_univ_three]; exact hi)
  exact ⟨⟨f,g⟩,funext fun i => eq (congrFun hf i) (congrFun hg i)⟩

end Heat.Helmholtz.Elliptic
