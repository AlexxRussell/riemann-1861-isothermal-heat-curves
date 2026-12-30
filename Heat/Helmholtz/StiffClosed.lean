module

public import Heat.Helmholtz.StiffAnnihilate

@[expose] public section

/-! Probing the fifth spatial derivatives and the eighth profile derivative simultaneously. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}

open Ray (Tensor Path Top packet)
open Conic (RingC)
open ScalarJet (P R)
variable {T : Tensor 5}


abbrev Task := Path 5 ⊕ Unit

def unknown (D : Bundle p) : Task → Batch p :=
  Sum.elim (Ray.atWord 5 D.r) (fun _ => D.X 8)

def Rigid (s : I → Batch p) (D : Bundle p) (x : Ω) :=
  ∀ (w : Task → ℝ), Probe (readAt p) s (unknown D) x w →
    ∀ A, Sense s (unknown D) x w 5 D.r A → Annihilates D x A → A ∈ vanish (p x) 5

lemma rigid_of_apart (ha : ScalarJet.Ordinary (D.eta x) (D.C x)) : Rigid s D x :=
  fun _ _ _ _ h => h.ordinary ha

lemma injective (h : Visible s D 8) (he : Rigid s D x)
    (w : Task → ℝ) (hv : Probe (readAt p) s (unknown D) x w) : w = 0 := by
  have ht : Top s (unknown D) x w D.r (fun a : Path 5 => w (.inl a)) :=
    fun a => Lead.variable (u:=unknown D) (v:=w) (.inl a)
  have ha : Lead (readAt p) s (unknown D) x w (D.X 8) (w (.inr ())) :=
    Lead.variable (u:=unknown D) (v:=w) (.inr ())
  have hr := Ray.sense_top ht hv h.label
  have hh := Ray.packet_vanish ht hv h.label
  have hl := Ray.harmonic ht hv h.drift
  have hk := corrected_order (D.C x) (D.eta x) hh
  have hz := he w hv _ (hr.change (by rw [←neg_sub];exact neg_mem hk)) (annihilate h hv ha hr hh hl)
  have hg := sub_mem hz hk
  rw [sub_sub_cancel] at hg
  funext a
  rcases a with a|⟨⟩
  · exact congrFun (Ray.recover ht hv hg) a
  exact eighth h hv ha hr hh hl

theorem determine [Finite I] (h : Visible s D 7) (he : ∀ x, Rigid s D x) :
    Jet s 5 D.r ∧ Visible s D 9 := by
  have ha := h.more (seventh h)
  have ht := reconstruct (fun x w => injective ha (he x) w)
  exact ⟨Ray.extend_jet h.label (fun w => ht (.inl w)),ha.more (ht (.inr ()))⟩

theorem apart [Finite I] (h : Visible s D 7) (he : ∀ x, ScalarJet.Ordinary (D.eta x) (D.C x)) :
    Jet s 5 D.r ∧ Visible s D 9 :=
  determine h (fun x => rigid_of_apart (he x))

end Stiff

end Heat.Helmholtz.Rational
