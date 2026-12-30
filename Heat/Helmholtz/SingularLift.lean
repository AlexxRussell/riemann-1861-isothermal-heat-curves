module

public import Heat.Helmholtz.SingularProlong

@[expose] public section

/-! The repeated real characteristic can be resolved by the first tangential identity and the second contraction. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul transport walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}

def principal (X : Model p) : Surface p := H X.a - X.V 0 0 • H X.b

def Primary (X Y : Model p) :=
  ¬ isotropic X ∨ IsRound X (principal X) ∧ IsRound Y (principal Y)

structure Step (M : Law) (X Y : Model p) (V : Vec p) (n : ℕ) : Prop where
  left : System M X
  right : System M Y
  ordinary : Spatial (strand V n) 2 X Y
  previous : Spatial (prior V n) 3 X Y
  label : Agreement (strand V n) 3 X Y

variable {L K : Surface p}

lemma Step.contact (h : Step M X Y V n) : Contact (strand V n) X Y :=
  Singular.contact h.left h.right h.ordinary h.label

abbrev pairA (X Y : Model p) (V : Vec p) (n : ℕ) := cube V n (Y.a-X.a)
abbrev pairB (X Y : Model p) (V : Vec p) (n : ℕ) := cube V n (Y.b-X.b)

lemma Step.kernel (h : Step M X Y V n) : Kernel X (pairA X Y V n) (pairB X Y V n) :=
  h.ordinary.kernel h.left h.right h.previous h.label

lemma Step.prolong (h : Step M X Y V n) :
    Prolong V n (principal X) (principal Y) (pairA X Y V n-pivot X • pairB X Y V n) :=
  (prolong_H h.ordinary.first h.previous.first).sub
    ((prolong_H h.ordinary.last h.previous.last).smul h.contact.value)

lemma Step.first (h : Step M X Y V n) (hx : singular X) (he : Primary X Y) :
    pairA X Y V n-pivot X • pairB X Y V n = 0 := by
  have hk := h.kernel
  have hr := first_rad hx hk
  have hh := harm_sub hk.first hk.last (pivot X)
  rcases he with hi | ⟨hi,hj⟩
  · exact anisotropic hh hr (regular h.left) hi (first_trace hx hk)
  exact tangential hh hr (regular h.left) (h.prolong.round hi hj h.contact)

lemma Step.second (h : Step M X Y V n) (hx : singular X) (he : Primary X Y)
    (hl : ¬ exceptional X) : pairB X Y V n = 0 := by
  have hk := h.kernel
  have hr := h.first hx he
  exact anisotropic hk.last (last_rad hk hr) (regular h.left) hl (last_trace hk hr)

lemma Step.finish (h : Step M X Y V n) (hr : pairA X Y V n-pivot X • pairB X Y V n = 0)
    (hs : pairB X Y V n = 0) : Spatial (strand V n) 3 X Y := by
  rw [hs,smul_zero,sub_zero] at hr
  obtain ⟨ha,hb⟩ := h.ordinary.start h.left h.right h.previous
  exact ⟨ha.unique hr,hb.unique hs⟩

def Lift (M : Law) (X Y : Model p) :=
  ∀ {V : Vec p} {n : ℕ}, Step M X Y V n → Spatial (strand V n) 3 X Y

theorem ordinary (hx : singular X) (he : Primary X Y) (hl : ¬ exceptional X) : Lift M X Y :=
  fun {_ _} h => h.finish (h.first hx he) (h.second hx he hl)

theorem injective_lift (hi : Recovery.Injective X) : Lift M X Y :=
  fun {_ _} h => h.ordinary.recover h.left h.right h.previous h.label hi

lemma Lift.raises (h : Lift M X Y) (hx : System M X) (hy : System M Y) :
    Recovery.Raises X Y :=
  fun {_ _} hs hp hl => h ⟨hx,hy,hs,hp,hl⟩

end Heat.Helmholtz.Singular
