module

public import Heat.Helmholtz.WitnessFamily

@[expose] public section

/-! Directional derivative rules for the finite Gram computations. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

variable {W : Point → Point} {F G : Scalar}

structure Along (W : Point → Point) (f F : Scalar) : Prop where
  ana : ∀ x, AnalyticAt ℝ f x
  slope : ∀ x, D (W x) f x = F x

lemma Along.change (h : Along W f F) (he : ∀ x, F x = G x) : Along W f G :=
  ⟨h.ana,fun x => (h.slope x).trans (he x)⟩

lemma Along.const (W : Point → Point) (r : ℝ) : Along W (fun _ => r) (fun _ => 0) :=
  ⟨fun _ => analyticAt_const,fun _ => D_const _ _ _⟩

lemma Along.add (h : Along W f F) (k : Along W g G) :
    Along W (fun x => f x + g x) (fun x => F x + G x) :=
  ⟨fun x => (h.ana x).add (k.ana x),
    fun x => by rw [D_add _ (h.ana x) (k.ana x),h.slope,k.slope]⟩

lemma Along.sub (h : Along W f F) (k : Along W g G) :
    Along W (fun x => f x - g x) (fun x => F x - G x) :=
  ⟨fun x => (h.ana x).sub (k.ana x),
    fun x => by rw [D_sub _ (h.ana x) (k.ana x),h.slope,k.slope]⟩

lemma Along.mul (h : Along W f F) (k : Along W g G) :
    Along W (fun x => f x * g x) (fun x => F x * g x + f x * G x) :=
  ⟨fun x => (h.ana x).mul (k.ana x),
    fun x => by rw [D_mul _ (h.ana x) (k.ana x),h.slope,k.slope]⟩

lemma Along.times (h : Along W f F) (r : ℝ) :
    Along W (fun x => r * f x) (fun x => r * F x) :=
  ((Along.const W r).mul h).change fun _ => by ring

lemma Along.pow (h : Along W f F) (n : ℕ) :
    Along W (fun x => f x ^ n) (fun x => n * f x ^ (n-1) * F x) := by
  refine ⟨fun x => (h.ana x).pow n,fun x => ?_⟩
  change D (W x) (f^n) x = _
  have hd := (D_line (W x) (h.ana x)).pow n
  simpa only [zero_smul,add_zero,h.slope] using (D_line (W x) ((h.ana x).pow n)).unique hd

lemma Along.exp (h : Along W f F) :
    Along W (fun x => Real.exp (f x)) (fun x => Real.exp (f x) * F x) := by
  refine ⟨fun x => (h.ana x).rexp,fun x => ?_⟩
  change D (W x) (Real.exp ∘ f) x = _
  have hd := (D_line (W x) (h.ana x)).exp
  simpa only [zero_smul,add_zero,h.slope] using (D_line (W x) (h.ana x).rexp).unique hd

lemma Along.coord (W : Point → Point) (i : Fin 3) :
    Along W (fun x => x i) (fun x => W x i) := by
  refine ⟨fun x => anaCoord analyticAt_id i,fun x => ?_⟩
  rw [D_coord (W x) (A:=fun y => y) (x:=x) analyticAt_id i]
  simp [D]

lemma Along.sq (h : Along W f F) : Along W (fun x => f x ^ 2) (fun x => 2*f x*F x) :=
  (h.pow 2).change fun _ => by norm_num

end Heat.Helmholtz.Witness
