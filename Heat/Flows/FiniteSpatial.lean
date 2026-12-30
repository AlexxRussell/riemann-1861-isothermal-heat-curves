module

public import Heat.Flows.FieldDimension
public import Heat.Flows.HeatSmooth

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace FiniteHeat
open Snapshot Heat.Helmholtz Quadratic Thermal
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b f g : Scalar} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t : ℝ} {n : ℕ}

/-- A single relation covers both fibre conventions and their intermediate
identifications. Only its restriction to the domain will be used. -/
def descends (B : Set Point) (E : Point → Point → Prop) (f : Scalar) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, E x y → f x = f y

def arcs (B : Set Point) (a b : Scalar) (x y : Point) : Prop := y ∈ arc a b B x
def fibres (a b : Scalar) (x y : Point) : Prop := pair a b x = pair a b y

lemma arcs_iff : descends B (arcs B a b) f ↔ basicOnArcs a b B f := by
  constructor
  · intro h z hz x hx y hy
    exact (h _ hz _ (on_arc hx).1 hx).symm.trans (h _ hz _ (on_arc hy).1 hy)
  intro h x hx y _ hy
  exact h _ hx _ (mem_arc _ _ hx) _ hy

lemma fibres_iff : descends B (fibres a b) f ↔ basicOnFibres a b B f := Iff.rfl

def spatial (B : Set Point) (E : Point → Point → Prop) (f : Scalar) : Prop :=
  AnalyticOnNhd ℝ f B ∧ descends B E f

def stable (B : Set Point) (E : Point → Point → Prop) (f : Scalar) : Prop :=
  ∀ n : ℕ, spatial B E (laplacian^[n] f)

def solves (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (u : ℝ → Scalar) :=
  ClassicalOn B I u ∧ (∀ t ∈ I, descends B E (u t))

lemma solves.lap (h : solves B E I u) (ho : IsOpen B) (hi : IsOpen I) :
    solves B E I (timeLap u) := by
  refine ⟨h.1.derivative ho hi,?_⟩
  intro t ht x hx y hy he
  have he' : (fun s => u s x) =ᶠ[𝓝 t] fun s => u s y :=
    (hi.eventually_mem ht).mono fun s hs => h.2 s hs x hx y hy he
  exact (h.1.heat t ht x hx).2.unique ((h.1.heat t ht y hy).2.congr_of_eventuallyEq he')

lemma solves.slice (h : solves B E I u) (ho : IsOpen B) (hi : IsOpen I) (ht : t ∈ I) :
    stable B E (u t) := by
  intro n
  induction n generalizing u with
  | zero => exact ⟨h.1.spatial_analytic ho hi t ht,h.2 t ht⟩
  | succ n ih => exact ih (h.lap ho hi)

lemma stable.spatial (h : stable B E f) : spatial B E f := h 0

lemma stable.lap (h : stable B E f) : stable B E (laplacian f) := fun n => h (n+1)

lemma stable.space (h : stable B (arcs B a b) f) : Space B a b f :=
  ⟨h.spatial.1,arcs_iff.mp h.spatial.2,arcs_iff.mp h.lap.spatial.2⟩

lemma stable.congr (h : stable B E f) (ho : IsOpen B) (he : EqOn f g B) : stable B E g := by
  have e (n : ℕ) : EqOn (laplacian^[n] f) (laplacian^[n] g) B := by
    induction n with
    | zero => exact he
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact fun _ hx => lap_congr (ih.eventuallyEq_of_mem (ho.mem_nhds hx))
  intro n
  exact ⟨fun _ hx => ((h n).1 _ hx).congr ((e n).eventuallyEq_of_mem (ho.mem_nhds hx)),
    fun x hx y hy hxy => ((e n) hx).symm.trans (((h n).2 _ hx _ hy hxy).trans ((e n) hy))⟩

lemma stable.const (B : Set Point) (E : Point → Point → Prop) (c : ℝ) :
    stable B E (fun _ => c) := by
  intro n
  induction n generalizing c with
  | zero => exact ⟨fun _ _ => analyticAt_const,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply,show laplacian (fun _ => c) = fun _ => 0 by
      funext x; simp [laplacian,coordinate]]
    exact ih 0


lemma stable.linear (hf : stable B E f) (hg : stable B E g) (ho : IsOpen B) (r s : ℝ) :
    stable B E (fun x => r*f x+s*g x) := by
  have eq (n : ℕ) : EqOn (laplacian^[n] (fun x => r*f x+s*g x))
      (fun x => r*(laplacian^[n] f) x+s*(laplacian^[n] g) x) B := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      intro x hx
      rw [lap_congr (ih.eventuallyEq_of_mem (ho.mem_nhds hx))]
      simpa only [add_zero] using lap_affine ((hf n).1 x hx).contDiffAt
        ((hg n).1 x hx).contDiffAt r s 0
  intro n
  refine ⟨fun x hx => (((analyticAt_const.mul ((hf n).1 x hx)).add
    (analyticAt_const.mul ((hg n).1 x hx)))).congr
      ((eq n).eventuallyEq_of_mem (ho.mem_nhds hx)).symm,?_⟩
  intro x hx y hy hxy
  rw [eq n hx,eq n hy]
  dsimp only
  rw [(hf n).2 x hx y hy hxy,(hg n).2 x hx y hy hxy]

def view (B : Set Point) : Scalar →ₗ[ℝ] (B → ℝ) where
  toFun f x := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma view_eq : view B f = view B g ↔ EqOn f g B :=
  ⟨fun h _ hx => congrFun h ⟨_,hx⟩,fun h => funext fun x => h x.property⟩

/-- Restrict before taking dimension, so that values outside the domain
cannot supply spurious degrees of freedom. -/
def core (ho : IsOpen B) (E : Point → Point → Prop) : Submodule ℝ (B → ℝ) where
  carrier := {z | ∃ f, stable B E f ∧ view B f = z}
  zero_mem' := ⟨_,stable.const B E 0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨_,hf.linear hg ho 1 1,?_⟩
    funext x
    exact congrArg₂ (· + ·) (one_mul (f x)) (one_mul (g x))
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    refine ⟨_,hf.linear hf ho c 0,?_⟩
    funext x
    change c * f x + 0 * f x = c * f x
    simp

lemma mem_core (ho : IsOpen B) : view B f ∈ core ho E ↔ stable B E f := by
  constructor
  · rintro ⟨g,hg,he⟩
    exact hg.congr ho (view_eq.mp he)
  exact fun hf => ⟨_,hf,rfl⟩


def extend (B : Set Point) : (B → ℝ) →ₗ[ℝ] Scalar := by
  classical
  exact {
    toFun := fun f x => if h : x ∈ B then f ⟨x,h⟩ else 0
    map_add' := fun v w => by funext x; by_cases h : x ∈ B <;> simp [h]
    map_smul' := fun c v => by funext x; by_cases h : x ∈ B <;> simp [h] }

@[simp] lemma extend_mem (f : B → ℝ) {p : Point} (hp : p ∈ B) :
    extend B f p = f ⟨p,hp⟩ := by simp [extend,hp]

@[simp] lemma view_extend (f : B → ℝ) : view B (extend B f) = f :=
  funext fun x => extend_mem f x.property

variable {ho : IsOpen B}

lemma core_stable (v : core ho E) : stable B E (extend B v) := by
  apply (mem_core ho).mp
  rw [view_extend]
  exact v.property

def generator (ho : IsOpen B) (E : Point → Point → Prop) : core ho E →ₗ[ℝ] core ho E where
  toFun v := ⟨view B (laplacian (extend B v)),(mem_core ho).mpr (core_stable v).lap⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    change laplacian (extend B (v.val + w.val)) x =
      laplacian (extend B v) x + laplacian (extend B w) x
    rw [map_add]
    change laplacian (fun y => extend B v.val y + extend B w.val y) x = _
    have hv := (core_stable v).spatial.1 _ x.property
    have hw := (core_stable w).spatial.1 _ x.property
    simpa only [one_mul,add_zero] using lap_affine hv.contDiffAt hw.contDiffAt 1 1 0
  map_smul' c v := by
    apply Subtype.ext
    funext x
    change laplacian (extend B (c • v.val)) x = c * laplacian (extend B v) x
    rw [map_smul]
    change laplacian (fun y => c * extend B v.val y) x = _
    have hv := (core_stable v).spatial.1 _ x.property
    simpa only [zero_mul,add_zero] using lap_affine hv.contDiffAt hv.contDiffAt c 0 0

lemma generator_apply (v : core ho E) (x : B) :
    (generator ho E v).val x = laplacian (extend B v) x := rfl

end FiniteHeat
end Heat.Flows
